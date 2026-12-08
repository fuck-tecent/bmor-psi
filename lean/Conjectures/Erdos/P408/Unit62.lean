import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58
import Conjectures.Erdos.P408.Unit59
import Conjectures.Erdos.P408.Unit60
import Conjectures.Erdos.P408.Unit61
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Int.CardIntervalMod

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset
theorem eventually_sum_sup_normSq_le (Cm CU: ℝ) (hCm: 0 ≤ Cm) :
    ∀ᶠ x : ℝ in atTop, ∀ κ' : ℝ, IntegerKernelBound x Cm κ' →
      ∀ (R : ℝ) (c : ℕ → ℂ) (𝒥 : Finset ℤ),
        Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ R → R ≤ x →
        (∀ u, ‖c u‖ ≤ Real.log x ^ CU) →
        (𝒥.card : ℝ) * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 →
        (∀ j ∈ 𝒥, |(j : ℝ)| ≤ 2 * (x * Real.log x ^ (Cm + 2))) →
        ∃ s : ℤ → ℝ,
          (∀ j ∈ 𝒥, ∀ t ∈ Set.Icc (j : ℝ) (j + 1),
            ‖(R : ℂ)⁻¹ * ∑ u ∈ Finset.Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
                c u * (u : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤ s j) ∧
          ∑ j ∈ 𝒥, s j ≤ 9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4) := by
  filter_upwards [eventually_log_rpow_le_self (Cm + 3),
    Real.tendsto_log_atTop.eventually_ge_atTop 10, eventually_ge_atTop (5 : ℝ)]
    with x hxL hL hx5
  intro κ' hK R c 𝒥 hR₁ hR₂ hc h𝒥 h𝒥T
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hR₁
  have hR1 : 1 ≤ R := le_trans (Real.one_le_exp (by
    have : 0 < Real.log L := Real.log_pos (by linarith)
    positivity)) hR₁
  set T₀ := x * L ^ (Cm + 2) with hT₀
  have hT₀x : 9 * L ^ (Cm + 2) ≤ x := by
    have h : L ^ (Cm + 3) = L ^ (Cm + 2) * L := by
      rw [show Cm + 3 = (Cm + 2) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
    have : 0 ≤ L ^ (Cm + 2) := by positivity
    nlinarith
  have hT₀0 : 0 ≤ T₀ := by positivity
  set S := Ioc ⌊R⌋₊ ⌊2 * R⌋₊ with hS
  have hSpos : ∀ u ∈ S, 0 < u := fun u hu => by
    rw [mem_Ioc] at hu
    omega
  set f : ℝ → ℝ := fun t => ‖(R : ℂ)⁻¹ * ∑ u ∈ S, c u * (u : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
  have hf : Continuous f := by
    refine ((continuous_const.mul (continuous_finsetSum _ fun u hu =>
      continuous_const.mul ?_)).norm).pow 2
    simp_rw [OneSided.natCast_cpow_mul_I (hSpos u hu).ne']
    fun_prop
  have hmax : ∀ j : ℤ, ∃ τ ∈ Set.Icc (j : ℝ) (j + 1), ∀ t ∈ Set.Icc (j : ℝ) (j + 1),
      f t ≤ f τ := fun j =>
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith)) hf.continuousOn
  choose τ hτ hτmax using hmax
  refine ⟨fun j => f (τ j), fun j _ t ht => hτmax j t ht, ?_⟩
  set M := ⌊2 * T₀⌋ with hM
  have h𝒥M : 𝒥 ⊆ Icc (-M) M := by
    intro j hj
    have h := abs_le.1 (h𝒥T j hj)
    rw [mem_Icc]
    constructor
    · have : -j ≤ M := Int.le_floor.2 (by push_cast; linarith)
      omega
    · exact Int.le_floor.2 h.2
  set e : ℤ → ℕ → ℂ := fun j u => (u : ℂ) ^ ((τ j : ℂ) * Complex.I)
  set Rw := 3 * (R + 1) + |κ'| * R * (4 * (1 + Real.log (M - -M + 1).toNat) + 1) with hRw
  have hRw0 : 0 ≤ Rw := by positivity
  have hentry : ∀ j ∈ 𝒥, ∀ j' ∈ 𝒥, ‖∑ u ∈ S, e j u * starRingEnd ℂ (e j' u)‖ ≤
      (if |j - j'| ≤ 1 then R + 1 else 0) +
        |κ'| * R * (2 * |((j - j' : ℤ) : ℝ)|⁻¹ + Real.exp (-L ^ (0.95 : ℝ))) := by
    intro j hj j' hj'
    have hG : ∑ u ∈ S, e j u * starRingEnd ℂ (e j' u) =
        ∑ u ∈ S, (u : ℂ) ^ (((τ j - τ j' : ℝ) : ℂ) * Complex.I) :=
      sum_congr rfl fun u hu => natCast_cpow_mul_I_mul_conj_cpow (hSpos u hu).ne' _ _
    rw [hG]
    have hsecond : 0 ≤ |κ'| * R *
        (2 * |((j - j' : ℤ) : ℝ)|⁻¹ + Real.exp (-L ^ (0.95 : ℝ))) := by positivity
    obtain ⟨hτj₁, hτj₂⟩ := hτ j
    obtain ⟨hτj'₁, hτj'₂⟩ := hτ j'
    have hjj' : |((j - j' : ℤ) : ℝ)| ≤ |τ j - τ j'| + 1 := by
      push_cast
      rw [abs_le]
      constructor <;> cases abs_cases (τ j - τ j') <;> linarith
    by_cases h₁ : |j - j'| ≤ 1
    · rw [ite_eq_left h₁]
      refine le_add_of_le_of_nonneg ((norm_sum_le _ _).trans ?_) hsecond
      calc ∑ u ∈ S, ‖(u : ℂ) ^ (((τ j - τ j' : ℝ) : ℂ) * Complex.I)‖ = #S := by
            rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            exact sum_congr rfl fun u hu => norm_natCast_cpow_ofReal_mul_I (hSpos u hu) _
        _ ≤ R + 1 := card_Ioc_floor_le hR0.le
    · rw [ite_eq_right h₁, zero_add]
      have h₂ : (2 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast (show (2 : ℤ) ≤ |j - j'| by omega)
      have h : 1 ≤ |τ j - τ j'| := by linarith
      have hΔ : |τ j - τ j'| ≤ x ^ 3 := by
        have h₃ := h𝒥T j hj
        have h₄ := h𝒥T j' hj'
        have h₅ : |τ j - τ j'| ≤ 4 * T₀ + 2 := by
          rw [abs_le] at h₃ h₄ ⊢
          constructor <;> linarith
        have h₆ : 4 * T₀ + 2 ≤ x ^ 3 := by
          have : 4 * T₀ ≤ x * x := by
            rw [hT₀]
            nlinarith
          nlinarith
        linarith
      have hk1 : ((1 : ℕ) : ℝ) ≤ L ^ Cm := by
        rw [Nat.cast_one]
        exact Real.one_le_rpow (by linarith) hCm
      have hK' := hK R R (2 * R) hR₁ hR₂ le_rfl le_rfl 1 0 le_rfl hk1 (τ j - τ j') h hΔ
      have hfil : S.filter (· ≡ 0 [MOD 1]) = S :=
        filter_true_of_mem fun u _ => Nat.modEq_one
      rw [hfil] at hK'
      have hinv : (1 + |τ j - τ j'|)⁻¹ ≤ 2 * |((j - j' : ℤ) : ℝ)|⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
        calc (1 + |τ j - τ j'|)⁻¹ * |((j - j' : ℤ) : ℝ)|
            ≤ (1 + |τ j - τ j'|)⁻¹ * (2 * (1 + |τ j - τ j'|)) := by
              gcongr
              linarith
          _ = 2 := by field_simp
      calc ‖∑ u ∈ S, (u : ℂ) ^ (((τ j - τ j' : ℝ) : ℂ) * Complex.I)‖
          = R * (R⁻¹ * ‖∑ u ∈ S, (u : ℂ) ^ (((τ j - τ j' : ℝ) : ℂ) * Complex.I)‖) := by
            field_simp
        _ ≤ R * (κ' * ((1 + |τ j - τ j'|)⁻¹ + Real.exp (-L ^ (0.95 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hK' hR0.le
        _ ≤ R * (|κ'| * (2 * |((j - j' : ℤ) : ℝ)|⁻¹ + Real.exp (-L ^ (0.95 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hR0.le
            calc κ' * ((1 + |τ j - τ j'|)⁻¹ + Real.exp (-L ^ (0.95 : ℝ)))
                ≤ |κ'| * ((1 + |τ j - τ j'|)⁻¹ + Real.exp (-L ^ (0.95 : ℝ))) :=
                  mul_le_mul_of_nonneg_right (le_abs_self κ') (by positivity)
              _ ≤ _ := by gcongr
        _ = _ := by ring
  have hrow : ∀ j ∈ 𝒥, ∑ j' ∈ 𝒥, ‖∑ u ∈ S, e j u * starRingEnd ℂ (e j' u)‖ ≤ Rw := by
    intro j hj
    have hnear : ∑ j' ∈ 𝒥, (if |j - j'| ≤ 1 then R + 1 else 0) ≤ 3 * (R + 1) := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have hsub : {j' ∈ 𝒥 | |j - j'| ≤ 1} ⊆ Icc (j - 1) (j + 1) := fun j' hj' => by
        rw [mem_filter] at hj'
        rw [mem_Icc]
        constructor <;> cases abs_cases (j - j') <;> omega
      have hcard : (#{j' ∈ 𝒥 | |j - j'| ≤ 1} : ℝ) ≤ 3 := by
        have h := card_le_card hsub
        rw [Int.card_Icc, show j + 1 + 1 - (j - 1) = 3 by ring] at h
        exact_mod_cast h
      nlinarith
    have hfar := sum_inv_abs_intCast_sub_le h𝒥M (h𝒥M hj)
    calc ∑ j' ∈ 𝒥, ‖∑ u ∈ S, e j u * starRingEnd ℂ (e j' u)‖
        ≤ ∑ j' ∈ 𝒥, ((if |j - j'| ≤ 1 then R + 1 else 0) +
            |κ'| * R * (2 * |((j - j' : ℤ) : ℝ)|⁻¹ + Real.exp (-L ^ (0.95 : ℝ)))) :=
          sum_le_sum fun j' hj' => hentry j hj j' hj'
      _ = ∑ j' ∈ 𝒥, (if |j - j'| ≤ 1 then R + 1 else 0) + |κ'| * R *
            (2 * ∑ j' ∈ 𝒥, |((j - j' : ℤ) : ℝ)|⁻¹ + #𝒥 * Real.exp (-L ^ (0.95 : ℝ))) := by
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ Rw := by
          have h := mul_le_mul_of_nonneg_left (show 2 * ∑ j' ∈ 𝒥, |((j - j' : ℤ) : ℝ)|⁻¹ +
            #𝒥 * Real.exp (-L ^ (0.95 : ℝ)) ≤
              4 * (1 + Real.log (M - -M + 1).toNat) + 1 by linarith)
            (by positivity : 0 ≤ |κ'| * R)
          rw [hRw]
          linarith
  have hlogM : Real.log (M - -M + 1).toNat ≤ 2 * L := by
    have hM0 : 0 ≤ M := Int.floor_nonneg.2 (by positivity)
    have hcast : (((M - -M + 1).toNat : ℕ) : ℝ) = 2 * M + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have hMle : (M : ℝ) ≤ 2 * T₀ := Int.floor_le _
    rw [hcast]
    have hpos : (0 : ℝ) < 2 * M + 1 := by
      have : (0 : ℝ) ≤ M := by exact_mod_cast hM0
      linarith
    rw [show 2 * L = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring]
    refine Real.log_le_log hpos ?_
    have : 4 * T₀ ≤ x * x / 2 := by
      rw [hT₀]
      nlinarith
    nlinarith
  have hRwle : Rw ≤ 9 * (1 + |κ'|) * R * L := by
    rw [hRw]
    have hk0 := abs_nonneg κ'
    have h₁ : 4 * (1 + Real.log (M - -M + 1).toNat) + 1 ≤ 9 * L := by
      nlinarith
    have h₂ : |κ'| * R * (4 * (1 + Real.log (M - -M + 1).toNat) + 1) ≤
        |κ'| * R * (9 * L) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    nlinarith [mul_nonneg hk0 hR0.le]
  have hcoef : ∑ u ∈ S, ‖c u‖ ^ 2 ≤ 2 * R * L ^ (2 * CU) := by
    have hcu : ∀ u, ‖c u‖ ^ 2 ≤ L ^ (2 * CU) := by
      intro u
      calc ‖c u‖ ^ 2 ≤ (L ^ CU) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc u) 2
        _ = L ^ (2 * CU) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
            ring_nf
    calc ∑ u ∈ S, ‖c u‖ ^ 2 ≤ ∑ _u ∈ S, L ^ (2 * CU) := sum_le_sum fun u _ => hcu u
      _ = #S * L ^ (2 * CU) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (R + 1) * L ^ (2 * CU) := by
          gcongr
          exact card_Ioc_floor_le hR0.le
      _ ≤ 2 * R * L ^ (2 * CU) := by
          gcongr
          linarith
  have hgram := sum_norm_sq_le_of_gram_rowSum 𝒥 S e c hRw0 hrow
  have hL4 : L ^ (2 * CU + 4) = L ^ (2 * CU) * L ^ (4 : ℕ) := by
    rw [Real.rpow_add hL0, ← Real.rpow_natCast]
    norm_num
  calc ∑ j ∈ 𝒥, f (τ j) = R⁻¹ ^ 2 * ∑ j ∈ 𝒥, ‖∑ u ∈ S, c u * e j u‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [f, e]
        rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    _ ≤ R⁻¹ ^ 2 * (9 * (1 + |κ'|) * R * L * (2 * R * L ^ (2 * CU))) := by
        gcongr
        exact hgram.trans (mul_le_mul hRwle hcoef (by positivity) (by positivity))
    _ = 9 * (1 + |κ'|) * L ^ (2 * CU) * (2 * L) := by
        field_simp
    _ ≤ 9 * (1 + |κ'|) * L ^ (2 * CU + 4) := by
        rw [hL4]
        have : 2 * L ≤ L ^ 4 := by
          have h₁ : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith
        have : 0 ≤ 9 * (1 + |κ'|) * L ^ (2 * CU) := by positivity
        nlinarith
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset
theorem card_primeFactors_le {n: ℕ} (hn: 1 ≤ n) :
    (#n.primeFactors : ℝ) ≤ 2 * Real.log n := by
  have h₁ : 2 ^ #n.primeFactors ≤ ∏ p ∈ n.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h₂ : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h : ((2 ^ #n.primeFactors : ℕ) : ℝ) ≤ n := by exact_mod_cast h₁.trans h₂
  have hlog := Real.log_le_log (by positivity) h
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have h2 := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) #n.primeFactors]
theorem abs_sum_filter_prod_dvd_le {d: ℕ} (F: Fin d → Finset ℕ)
    (hF : ∀ i, ∀ p ∈ F i, p.Prime) (Bc : (Fin d → ℕ) → ℝ) (hBc : ∀ Q, |Bc Q| ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    |∑ Q ∈ (Fintype.piFinset F) with ∏ i, Q i ∣ n, Bc Q| ≤ (#n.primeFactors : ℝ) ^ d := by
  have hsub : (Fintype.piFinset F).filter (fun Q => ∏ i, Q i ∣ n) ⊆
      Fintype.piFinset fun _ : Fin d => n.primeFactors := by
    intro Q hQ
    rw [mem_filter, Fintype.mem_piFinset] at hQ
    rw [Fintype.mem_piFinset]
    intro i
    exact Nat.mem_primeFactors.2 ⟨hF i _ (hQ.1 i),
      (dvd_prod_of_mem Q (mem_univ i)).trans hQ.2, by omega⟩
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at hcard
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Q _ => hBc Q).trans ?_)
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open MeasureTheory
theorem measurable_dirichletSum (s: Finset ℕ) (c: ℕ → ℂ) :
    Measurable fun t : ℝ => ∑ p ∈ s, c p * (p : ℂ) ^ ((t : ℂ) * Complex.I) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_const.pow (Complex.measurable_ofReal.mul_const _))
theorem continuous_dirichletSum_Icc (N: ℕ) (c: ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ ((t : ℂ) * Complex.I) := by
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
  simp_rw [OneSided.natCast_cpow_mul_I hn0]
  fun_prop
theorem setIntegral_ordinary_le (s: Finset ℕ) (cs: ℕ → ℂ) (N: ℕ) (cq: ℕ → ℂ)
    {a b θ : ℝ} (hab : a ≤ b) :
    ∫ t in {t ∈ Set.Ioc a b | ‖∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
        ‖(∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) *
          ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      θ ^ 2 * ((b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ Finset.Icc 1 N, ‖cq n‖ ^ 2) := by
  set Ps := fun t : ℝ => ∑ p ∈ s, cs p * (p : ℂ) ^ ((t : ℂ) * Complex.I)
  set Q := fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, cq n * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  set O := {t ∈ Set.Ioc a b | ‖Ps t‖ ≤ θ}
  have hO : MeasurableSet O :=
    measurableSet_Ioc.inter (measurableSet_le (measurable_dirichletSum s cs).norm
      measurable_const)
  have hQ : Continuous fun t => θ ^ 2 * ‖Q t‖ ^ 2 :=
    continuous_const.mul ((continuous_dirichletSum_Icc N cq).norm.pow 2)
  have hint : IntegrableOn (fun t => θ ^ 2 * ‖Q t‖ ^ 2) (Set.Ioc a b) :=
    hQ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h₁ : ∫ t in O, ‖Ps t * Q t‖ ^ 2 ≤ ∫ t in O, θ ^ 2 * ‖Q t‖ ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
      (hint.mono_set fun t ht => ht.1) ((ae_restrict_iff' hO).2
        (Filter.Eventually.of_forall fun t ht => ?_))
    show ‖Ps t * Q t‖ ^ 2 ≤ θ ^ 2 * ‖Q t‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht.2 2) (by positivity)
  have h₂ : ∫ t in O, θ ^ 2 * ‖Q t‖ ^ 2 ≤ ∫ t in Set.Ioc a b, θ ^ 2 * ‖Q t‖ ^ 2 :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall fun t => by positivity)
      (Filter.Eventually.of_forall fun t ht => ht.1)
  have h₃ : ∫ t in Set.Ioc a b, θ ^ 2 * ‖Q t‖ ^ 2 = θ ^ 2 * ∫ t in a..b, ‖Q t‖ ^ 2 := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hab]
  exact h₁.trans (h₂.trans (h₃.trans_le (mul_le_mul_of_nonneg_left
    (OneSided.integral_norm_dirichlet_sq_le N cq a b) (sq_nonneg θ))))
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Finset
theorem sum_Ioc_natCast_mul_eq (a: ℕ → ℂ) (m: ℕ) {N: ℕ} (hN: m ≤ N) :
    ∑ k ∈ Ioc m N, (k : ℂ) * a k =
      N * ∑ k ∈ Ioc m N, a k - ∑ n ∈ Ico m N, ∑ k ∈ Ioc m n, a k := by
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ N hmN ih =>
      rw [sum_Ioc_succ_top hmN, sum_Ioc_succ_top hmN, sum_Ico_succ_top hmN, ih]
      push_cast
      ring
theorem norm_primeTwistPoly_le {x A' E Cm κ' : ℝ} (hP: PrimeTwistBound x A' E Cm κ')
    {H lo hi : ℝ} (hH₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ H) (hH₂ : H ≤ x)
    (hlo : H ≤ lo) (hhi : hi ≤ 2 * H) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : (k : ℝ) ≤ Real.log x ^ Cm)
    (χ : DirichletCharacter ℂ k) {u : ℝ} (hu₁ : Real.log x ^ E ≤ |u|) (hu₂ : |u| ≤ x ^ 3) :
    ‖(H : ℂ)⁻¹ * ∑ p ∈ (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime,
        χ p * (p : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ 4 * κ' * Real.log x ^ (-A') := by
  have hH0 : 0 < H := lt_of_lt_of_le (Real.exp_pos _) hH₁
  set B := κ' * Real.log x ^ (-A') with hB
  set m := ⌊lo⌋₊
  set N := ⌊hi⌋₊
  set a : ℕ → ℂ := fun n => if n.Prime then χ n * (n : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * Complex.I)
    else 0 with ha
  have hS : ∀ n, ∑ k ∈ Ioc m n, a k = ∑ p ∈ (Ioc m n).filter Nat.Prime,
      χ p * (p : ℂ) ^ ((-1 : ℂ) + (u : ℂ) * Complex.I) := fun n => by
    rw [sum_filter]
  have hB0 : 0 ≤ B := by
    have h := hP H H H hH₁ hH₂ le_rfl (by linarith) k hk₁ hk₂ χ u hu₁ hu₂
    simp only [Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty, norm_zero] at h
    exact h
  have hSn : ∀ n ∈ Icc m N, ‖∑ k ∈ Ioc m n, a k‖ ≤ B := by
    intro n hn
    rw [mem_Icc] at hn
    rcases hn.1.eq_or_lt with h | h
    · rw [← h, Ioc_self, sum_empty, norm_zero]
      exact hB0
    · have hN1 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (h.trans_le hn.2)
      have hhi0 : 0 ≤ hi := (Nat.floor_pos.1 hN1).trans' zero_le_one
      have hnhi : (n : ℝ) ≤ 2 * H :=
        ((Nat.cast_le.2 hn.2).trans (Nat.floor_le hhi0)).trans hhi
      have h := hP H lo n hH₁ hH₂ hlo hnhi k hk₁ hk₂ χ u hu₁ hu₂
      rw [Nat.floor_natCast] at h
      rw [hS]
      exact h
  have hT : ∑ p ∈ (Ioc m N).filter Nat.Prime, χ p * (p : ℂ) ^ ((u : ℂ) * Complex.I) =
      ∑ k ∈ Ioc m N, (k : ℂ) * a k := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [ha]
    split_ifs with hn
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
      field_simp
    · rw [mul_zero]
  rw [hT, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH0.le]
  rcases le_or_gt m N with hmN | hmN
  · rw [sum_Ioc_natCast_mul_eq a m hmN]
    have h₁ : ‖(N : ℂ) * ∑ k ∈ Ioc m N, a k‖ ≤ N * B := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hSn N (mem_Icc.2 ⟨hmN, le_rfl⟩)) (Nat.cast_nonneg _)
    have h₂ : ‖∑ n ∈ Ico m N, ∑ k ∈ Ioc m n, a k‖ ≤ N * B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ico m N, ‖∑ k ∈ Ioc m n, a k‖ ≤ ∑ _n ∈ Ico m N, B :=
            sum_le_sum fun n hn => hSn n (Ico_subset_Icc_self hn)
        _ = (N - m : ℕ) * B := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N m) hB0
    have hN : (N : ℝ) ≤ 2 * H := by
      rcases Nat.eq_zero_or_pos N with h0 | hN1
      · rw [h0, Nat.cast_zero]
        linarith
      · exact (Nat.floor_le ((Nat.floor_pos.1 hN1).trans' zero_le_one)).trans hhi
    calc H⁻¹ * ‖(N : ℂ) * ∑ k ∈ Ioc m N, a k - ∑ n ∈ Ico m N, ∑ k ∈ Ioc m n, a k‖
        ≤ H⁻¹ * (N * B + N * B) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
      _ ≤ H⁻¹ * (4 * H * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
      _ = 4 * κ' * Real.log x ^ (-A') := by
          rw [hB]
          field_simp
  · rw [Ioc_eq_empty_of_le hmN.le, sum_empty, norm_zero, mul_zero]
    linarith
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset MeasureTheory
noncomputable def boxPoly (Y P V : ℝ) (sP spN uR : Finset ℕ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) : ℂ :=
  (∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
    (((P / Y : ℝ) : ℂ) * ((∑ p ∈ spN, χ p * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
      ∑ u ∈ uR, c u * (u : ℂ) ^ ((τ : ℂ) * Complex.I)))
theorem continuous_boxPoly {Y P V: ℝ} {sP spN uR: Finset ℕ} (hsP: ∀ n ∈ sP, 0 < n)
    (hspN : ∀ n ∈ spN, 0 < n) (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) : Continuous (boxPoly Y P V sP spN uR χ c) :=
  (continuous_sum_cpow (fun n hn => (hsP n hn).ne') _).mul (continuous_const.mul
    ((continuous_sum_cpow (fun n hn => (hspN n hn).ne') _).mul
      (continuous_sum_cpow (fun n hn => (huR n hn).ne') _)))
theorem norm_mulCoeff_le_primeFactors {I₁ I₂: Finset ℕ} (hI₁: ∀ m ∈ I₁, m.Prime)
    {u v : ℕ → ℂ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : ∀ m ∈ I₁, ‖u m‖ ≤ U)
    (hv : ∀ n ∈ I₂, ‖v n‖ ≤ V) {l : ℕ} (hl : l ≠ 0) :
    ‖OneSided.mulCoeff I₁ I₂ u v l‖ ≤ U * V * #l.primeFactors := by
  have hcard : #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} ≤ #l.primeFactors := by
    refine card_le_card_of_injOn Prod.fst (fun mn hmn => ?_) fun mn hmn mn' hmn' h => ?_
    · rw [mem_coe, mem_filter, mem_product] at hmn
      exact Nat.mem_primeFactors.2 ⟨hI₁ _ hmn.1.1, ⟨mn.2, hmn.2.symm⟩, hl⟩
    · rw [mem_coe, mem_filter, mem_product] at hmn hmn'
      have h₁ : 0 < mn.1 := (hI₁ _ hmn.1.1).pos
      have h₂ : mn.1 * mn.2 = mn.1 * mn'.2 := by rw [hmn.2, h, hmn'.2]
      exact Prod.ext h (Nat.eq_of_mul_eq_mul_left h₁ h₂)
  unfold OneSided.mulCoeff
  refine (norm_sum_le _ _).trans ?_
  calc ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, ‖u mn.1 * v mn.2‖
      ≤ ∑ mn ∈ I₁ ×ˢ I₂ with mn.1 * mn.2 = l, U * V := by
        refine sum_le_sum fun mn hmn => ?_
        rw [mem_filter, mem_product] at hmn
        rw [norm_mul]
        exact mul_le_mul (hu _ hmn.1.1) (hv _ hmn.1.2) (norm_nonneg _) hU
    _ = #{mn ∈ I₁ ×ˢ I₂ | mn.1 * mn.2 = l} * (U * V) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ #l.primeFactors * (U * V) := by
        gcongr
    _ = U * V * #l.primeFactors := by ring
theorem mul_sum_mul_sum_eq {spN uR: Finset ℕ} {N₁ N₂: ℕ}
    (h₁ : ∀ m ∈ spN, 1 ≤ m ∧ m ≤ N₁) (h₂ : ∀ n ∈ uR, 1 ≤ n ∧ n ≤ N₂) (z : ℂ) {k : ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) :
    z * ((∑ p ∈ spN, χ p * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        ∑ u ∈ uR, c u * (u : ℂ) ^ ((τ : ℂ) * Complex.I)) =
      ∑ n ∈ Icc 1 (N₁ * N₂), OneSided.mulCoeff spN uR (fun p => z * χ p) c n *
        (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [← OneSided.sum_mul_sum_eq h₁ h₂, ← mul_assoc]
  congr 1
  rw [mul_sum]
  simp_rw [mul_assoc]
theorem boxMeanValue_le {L Y P N R CU τ₁ τ₂: ℝ} (hL: 160 ≤ L) (hY: 0 < Y) (hP: 0 < P)
    (hPNR : P * N * R ≤ 2 * Y) {Nq : ℕ} (hNq : (Nq : ℝ) ≤ 4 * N * R)
    (hlog : Real.log Nq ≤ 2 * L) (h₁₂ : τ₁ ≤ τ₂) (hτ : (τ₂ - τ₁) * P ≤ Y) {cq : ℕ → ℂ}
    (hcq : ∀ n ∈ Icc 1 Nq, ‖cq n‖ ≤ P / Y * L ^ CU * (2 * Real.log n)) :
    (τ₂ - τ₁ + 8 * Nq * (1 + Real.log Nq)) * ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤
      L ^ (2 * CU + 5) := by
  have hL0 : 0 < L := by linarith
  set B := P / Y * L ^ CU * (4 * L) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤ Nq * B ^ 2 := by
    calc ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2 ≤ ∑ _n ∈ Icc 1 Nq, B ^ 2 := by
          refine sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (hcq n hn).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
          have : Real.log n ≤ Real.log Nq :=
            Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (mem_Icc.1 hn).2)
          linarith
      _ = Nq * B ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hNqP : (Nq : ℝ) * (P / Y) ≤ 8 := by
    rw [mul_div_assoc', div_le_iff₀ hY]
    nlinarith [Nat.cast_nonneg (α := ℝ) Nq]
  have hlog0 : 0 ≤ Real.log Nq := Real.log_natCast_nonneg Nq
  have hNq0 : (0 : ℝ) ≤ Nq := Nat.cast_nonneg _
  have hPY : 0 ≤ P / Y := by positivity
  set W := L ^ CU * (4 * L) with hW
  have hBW : B = P / Y * W := by rw [hB, hW]; ring
  have hW2 : W ^ 2 = 16 * L ^ (2 * CU + 2) := by
    have e₁ : (L ^ CU) ^ 2 = L ^ (2 * CU) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      ring_nf
    rw [hW, mul_pow, e₁, Real.rpow_add hL0, Real.rpow_two]
    ring
  have h₁ : (τ₂ - τ₁) * (Nq * B ^ 2) ≤ 8 * W ^ 2 := by
    rw [hBW]
    have : (τ₂ - τ₁) * (Nq * (P / Y * W) ^ 2) = ((τ₂ - τ₁) * (P / Y)) * (Nq * (P / Y)) * W ^ 2 :=
      by ring
    rw [this]
    have hτ' : (τ₂ - τ₁) * (P / Y) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hY]
      exact hτ
    have : 0 ≤ (τ₂ - τ₁) * (P / Y) := mul_nonneg (by linarith) hPY
    have : (τ₂ - τ₁) * (P / Y) * (Nq * (P / Y)) ≤ 1 * 8 :=
      mul_le_mul hτ' hNqP (by positivity) zero_le_one
    nlinarith [sq_nonneg W]
  have h₂ : 8 * Nq * (1 + Real.log Nq) * (Nq * B ^ 2) ≤ 512 * (1 + 2 * L) * W ^ 2 := by
    rw [hBW]
    have : 8 * Nq * (1 + Real.log Nq) * (Nq * (P / Y * W) ^ 2) =
        8 * (1 + Real.log Nq) * (Nq * (P / Y)) ^ 2 * W ^ 2 := by ring
    rw [this]
    have hsq : (Nq * (P / Y)) ^ 2 ≤ 64 := by
      have : 0 ≤ (Nq : ℝ) * (P / Y) := by positivity
      nlinarith
    have : 8 * (1 + Real.log Nq) * (Nq * (P / Y)) ^ 2 ≤ 8 * (1 + 2 * L) * 64 :=
      mul_le_mul (by linarith) hsq (by positivity) (by positivity)
    nlinarith [sq_nonneg W]
  have hL5 : L ^ (2 * CU + 5) = L ^ (2 * CU + 2) * L ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
    norm_num
    ring_nf
  have hL2 : 0 ≤ L ^ (2 * CU + 2) := by positivity
  calc (τ₂ - τ₁ + 8 * Nq * (1 + Real.log Nq)) * ∑ n ∈ Icc 1 Nq, ‖cq n‖ ^ 2
      ≤ (τ₂ - τ₁ + 8 * Nq * (1 + Real.log Nq)) * (Nq * B ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 8 * W ^ 2 + 512 * (1 + 2 * L) * W ^ 2 := by rw [add_mul]; linarith
    _ = (8 + 512 * (1 + 2 * L)) * 16 * L ^ (2 * CU + 2) := by rw [hW2]; ring
    _ ≤ L ^ (2 * CU + 5) := by
        rw [hL5]
        have : (8 + 512 * (1 + 2 * L)) * 16 ≤ L ^ 3 := by
          have : (160 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
          nlinarith
        nlinarith
theorem norm_smallPoly_le {P V vlo: ℝ} (hP: 1 ≤ P) (hvlo: 0 < vlo) (hV: vlo ≤ V)
    {sP : Finset ℕ} (hsP : ∀ p ∈ sP, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 2 * P) (τ : ℝ) :
    ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ 2 / vlo := by
  have hP0 : 0 < P := by linarith
  have hV0 : 0 < V := by linarith
  have hsub : sP ⊆ Ioc ⌊P⌋₊ ⌊2 * P⌋₊ := fun p hp => by
    obtain ⟨-, h₁, h₂⟩ := hsP p hp
    rw [mem_Ioc]
    exact ⟨(Nat.floor_lt hP0.le).2 h₁, Nat.le_floor h₂⟩
  have hcard : (#sP : ℝ) ≤ P + 1 :=
    (Nat.cast_le.2 (card_le_card hsub)).trans (card_Ioc_floor_le hP0.le)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ sP, ‖(((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)‖
      = #sP * (P * V)⁻¹ := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (hsP p hp).1.pos, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        simp
    _ ≤ (P + 1) * (P * V)⁻¹ := by gcongr
    _ ≤ 2 / vlo := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hvlo]
        nlinarith
structure BoxData (x Cm CU vlo Y P N R V lo hi : ℝ) (sP uR : Finset ℕ) (k : ℕ)
    (c : ℕ → ℂ) : Prop where
  hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y
  hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ))
  hP₁ : Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P
  hP₂ : P ≤ Real.exp (Real.log x ^ (0.36 : ℝ))
  hN₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ N
  hN₂ : N ≤ x
  hlo : N ≤ lo
  hhi : hi ≤ 2 * N
  hR₁ : Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤ R
  hR₂ : R ≤ x
  hPNR : P * N * R ≤ 2 * Y
  hV : vlo ≤ V
  hk₁ : 1 ≤ k
  hk₂ : (k : ℝ) ≤ Real.log x ^ Cm
  hsP : ∀ p ∈ sP, p.Prime ∧ P < p ∧ (p : ℝ) ≤ 2 * P
  huR : uR ⊆ Ioc ⌊R⌋₊ ⌊2 * R⌋₊
  hc : ∀ u ∈ uR, ‖c u‖ ≤ Real.log x ^ CU
theorem natFloor_le_of_le {a b: ℝ} (h: a ≤ b) (hb: 0 ≤ b): (⌊a⌋₊ : ℝ) ≤ b := by
  rcases le_or_gt 0 a with ha | ha
  · exact (Nat.floor_le ha).trans h
  · rw [Nat.floor_of_nonpos ha.le, Nat.cast_zero]
    exact hb
def BoxScales (Cm x: ℝ): Prop :=
  160 ≤ Real.log x ∧ 2 ≤ x ∧
    4 * Real.log x ^ (Cm + 2) * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
      Real.exp (Real.log x ^ (0.38 : ℝ)) ∧
    16 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x ∧ Real.log x ^ (Cm + 3) ≤ x
theorem eventually_boxScales (Cm: ℝ): ∀ᶠ x: ℝ in atTop, BoxScales Cm x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 160, eventually_ge_atTop 2,
    eventually_mul_rpow_mul_exp_le_exp (by norm_num : (0 : ℝ) ≤ 0.36)
      (by norm_num : (0.36 : ℝ) < 0.38) (Cm + 2) 4,
    eventually_mul_rpow_mul_exp_le_exp (by norm_num : (0 : ℝ) ≤ 0.47)
      (by norm_num : (0.47 : ℝ) < 1) 0 16,
    eventually_log_rpow_le_self (Cm + 3), eventually_gt_atTop 0] with x hL hx h₁ h₂ h₃ hx0
  refine ⟨hL, hx, h₁, ?_, h₃⟩
  rw [Real.rpow_zero, mul_one, Real.rpow_one, Real.exp_log hx0] at h₂
  exact h₂
theorem boxScales_of {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ} {k: ℕ} {c: ℕ → ℂ}
    (hCm : 0 ≤ Cm) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hs : BoxScales Cm x) :
    1 ≤ x * Real.log x ^ (Cm + 2) ∧ 4 * (x * Real.log x ^ (Cm + 2)) * P ≤ Y ∧
      2 * (x * Real.log x ^ (Cm + 2)) ≤ x ^ 3 ∧ Y ≤ x ^ 2 ∧
      ∀ Nq : ℕ, (Nq : ℝ) ≤ 4 * N * R → Real.log Nq ≤ 2 * Real.log x := by
  obtain ⟨hL, hx, h₁, h₂, h₃⟩ := hs
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hLC : 1 ≤ L ^ (Cm + 2) := Real.one_le_rpow (by linarith) (by linarith)
  have hLC' : L ^ (Cm + 2) ≤ x := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) h₃
  have he₁ : 1 ≤ Real.exp (L ^ (0.27 : ℝ)) := Real.one_le_exp (by positivity)
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hd.hP₁
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hd.hY₁
  have hexp : Real.exp (L ^ (0.47 : ℝ)) ≤ x := by
    have := Real.exp_pos (L ^ (0.47 : ℝ))
    linarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
  · calc 4 * (x * L ^ (Cm + 2)) * P ≤ 4 * (x * L ^ (Cm + 2)) * Real.exp (L ^ (0.36 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd.hP₂ (by positivity)
      _ = x * (4 * L ^ (Cm + 2) * Real.exp (L ^ (0.36 : ℝ))) := by ring
      _ ≤ x * Real.exp (L ^ (0.38 : ℝ)) := mul_le_mul_of_nonneg_left h₁ hx0.le
      _ ≤ Y := hd.hY₁
  · have : 2 * (x * L ^ (Cm + 2)) ≤ 2 * (x * x) := by gcongr
    have : 2 * (x * x) ≤ x ^ 3 := by nlinarith
    linarith
  · calc Y ≤ x * Real.exp (L ^ (0.47 : ℝ)) := hd.hY₂
      _ ≤ x * x := mul_le_mul_of_nonneg_left hexp hx0.le
      _ = x ^ 2 := by ring
  · intro Nq hNq
    rcases Nat.eq_zero_or_pos Nq with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    have hNR : 4 * N * R ≤ 8 * Y / P := by
      rw [le_div_iff₀ hP0]
      nlinarith [hd.hPNR]
    have hYP : 8 * Y / P ≤ x ^ 2 := by
      rw [div_le_iff₀ hP0]
      have : x * Real.exp (L ^ (0.47 : ℝ)) * 16 ≤ x * x := by nlinarith
      nlinarith [hd.hY₂, hd.hP₁]
    rw [show 2 * L = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring]
    exact Real.log_le_log (by exact_mod_cast hpos) (hNq.trans (hNR.trans hYP))
noncomputable def boxCoeff (Y P : ℝ) (spN uR : Finset ℕ) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) : ℕ → ℂ :=
  OneSided.mulCoeff spN uR (fun p => ((P / Y : ℝ) : ℂ) * χ p) c
theorem boxPoly_eq {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ} {k: ℕ} {c: ℕ → ℂ}
    (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c) (χ : DirichletCharacter ℂ k) (τ : ℝ) :
    boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ =
      (∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)) *
        ∑ n ∈ Icc 1 (⌊hi⌋₊ * ⌊2 * R⌋₊),
          boxCoeff Y P ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c n *
            (n : ℂ) ^ ((τ : ℂ) * Complex.I) := by
  rw [boxPoly, boxCoeff, mul_sum_mul_sum_eq]
  · intro m hm
    rw [mem_filter, mem_Ioc] at hm
    omega
  · intro n hn
    have := hd.huR hn
    rw [mem_Ioc] at this
    omega
theorem boxMeanValue_le' {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ} {k: ℕ}
    {c : ℕ → ℂ} (hCm : 0 ≤ Cm) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hs : BoxScales Cm x) (χ : DirichletCharacter ℂ k) {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂)
    (hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2))) :
    (τ₂ - τ₁ + 8 * (⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ) * (1 + Real.log (⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ))) *
        ∑ n ∈ Icc 1 (⌊hi⌋₊ * ⌊2 * R⌋₊),
          ‖boxCoeff Y P ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c n‖ ^ 2 ≤
      Real.log x ^ (2 * CU + 5) := by
  obtain ⟨hT₀, hT₀P, -, -, hlog⟩ := boxScales_of hCm hd hs
  have hL := hs.1
  have hx0 : 0 < x := by linarith [hs.2.1]
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hd.hP₁
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hd.hY₁
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hd.hN₁
  have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hd.hR₁
  have hNq : ((⌊hi⌋₊ * ⌊2 * R⌋₊ : ℕ) : ℝ) ≤ 4 * N * R := by
    push_cast
    have h₁ : (⌊hi⌋₊ : ℝ) ≤ 2 * N := natFloor_le_of_le hd.hhi (by positivity)
    have h₂ : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
    calc (⌊hi⌋₊ : ℝ) * ⌊2 * R⌋₊ ≤ 2 * N * (2 * R) :=
          mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
      _ = 4 * N * R := by ring
  refine boxMeanValue_le hL hY0 hP0 hd.hPNR hNq (hlog _ hNq) h₁₂ ?_ ?_
  · nlinarith
  · intro n hn
    have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
    refine (norm_mulCoeff_le_primeFactors (U := P / Y) (V := Real.log x ^ CU)
      (fun m hm => (mem_filter.1 hm).2) (by positivity) (by positivity) (fun m _ => ?_)
      (fun u hu => hd.hc u hu) hn0).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (DirichletCharacter.norm_le_one χ _)
    · exact mul_le_mul_of_nonneg_left (card_primeFactors_le (Nat.one_le_iff_ne_zero.2 hn0))
        (by positivity : 0 ≤ P / Y * Real.log x ^ CU)
theorem integral_boxPoly_le {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ} {k: ℕ}
    {c : ℕ → ℂ} (hvlo : 0 < vlo) (hCm : 0 ≤ Cm)
    (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c) (hs : BoxScales Cm x)
    (χ : DirichletCharacter ℂ k) {τ₁ τ₂ : ℝ} (h₁₂ : τ₁ ≤ τ₂)
    (hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2))) :
    ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2 ≤
      (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5) := by
  have hx0 : 0 < x := by linarith [hs.2.1]
  have hP1 : 1 ≤ P := le_trans (by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : 2 ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) := by
      have h := Real.add_one_le_exp (Real.log x ^ (0.27 : ℝ))
      have : 1 ≤ Real.log x ^ (0.27 : ℝ) :=
        Real.one_le_rpow (by linarith [hs.1]) (by norm_num)
      linarith
    linarith) hd.hP₁
  set Nq := ⌊hi⌋₊ * ⌊2 * R⌋₊
  set cq := boxCoeff Y P ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c
  have hQ : Continuous fun τ : ℝ =>
      ‖∑ n ∈ Icc 1 Nq, cq n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ^ 2 :=
    (continuous_dirichletSum_Icc Nq cq).norm.pow 2
  have hG : Continuous fun τ : ℝ =>
      ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2 :=
    (continuous_boxPoly (fun p hp => (hd.hsP p hp).1.pos)
      (fun p hp => (mem_filter.1 hp).2.pos)
      (fun u hu => by have := hd.huR hu; rw [mem_Ioc] at this; omega) χ c).norm.pow 2
  calc ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2
      ≤ ∫ τ in τ₁..τ₂, (2 / vlo) ^ 2 *
          ‖∑ n ∈ Icc 1 Nq, cq n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on h₁₂ (hG.intervalIntegrable _ _)
          ((hQ.const_mul _).intervalIntegrable _ _) fun τ _ => ?_
        rw [boxPoly_eq hd, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_smallPoly_le hP1 hvlo hd.hV hd.hsP τ) 2) (by positivity)
    _ = (2 / vlo) ^ 2 * ∫ τ in τ₁..τ₂,
          ‖∑ n ∈ Icc 1 Nq, cq n * (n : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5) := by
        refine mul_le_mul_of_nonneg_left ((OneSided.integral_norm_dirichlet_sq_le Nq cq τ₁ τ₂).trans
          ?_) (by positivity)
        exact boxMeanValue_le' hCm hd hs χ h₁₂ hlen
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset MeasureTheory
theorem eventually_exp_card_exceptional_le (K: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (K * (Real.log x ^ (0.36 : ℝ) +
        Real.log x ^ (0.73 : ℝ) * Real.log (Real.log x))) *
          Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually
      (TypeII.eventually_mul_log_rpow_le (2 * |K|) 1 _ (by norm_num : (0 : ℝ) < 0.22)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x h₁ hL
  set L := Real.log x
  have hL1 : 1 ≤ L := le_trans (Real.one_le_exp (by norm_num)) hL
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  rw [Real.rpow_one] at h₁
  have h36 : L ^ (0.36 : ℝ) ≤ L ^ (0.73 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h73 : 0 ≤ L ^ (0.73 : ℝ) := by positivity
  have hsum : L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L ≤ 2 * L ^ (0.73 : ℝ) * Real.log L := by
    nlinarith
  have h95 : L ^ (0.73 : ℝ) * L ^ (0.22 : ℝ) = L ^ (0.95 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hK : K * (L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L) ≤ L ^ (0.95 : ℝ) := by
    have hpos : 0 ≤ L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L := by positivity
    calc K * (L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L)
        ≤ |K| * (L ^ (0.36 : ℝ) + L ^ (0.73 : ℝ) * Real.log L) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hpos
      _ ≤ |K| * (2 * L ^ (0.73 : ℝ) * Real.log L) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg K)
      _ = L ^ (0.73 : ℝ) * (2 * |K| * Real.log L) := by ring
      _ ≤ L ^ (0.73 : ℝ) * L ^ (0.22 : ℝ) := mul_le_mul_of_nonneg_left h₁ h73
      _ = L ^ (0.95 : ℝ) := h95
  rw [← Real.exp_add, ← Real.exp_zero]
  exact Real.exp_le_exp.2 (by linarith)
theorem rpow_neg_sq {L a: ℝ} (hL: 0 ≤ L): (L ^ (-a)) ^ 2 = L ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
  ring_nf
theorem floor_mem_Icc_of_abs_le {t T: ℝ} (h: |t| ≤ T): ⌊t⌋ ∈ Icc (-⌈T⌉ - 1) ⌈T⌉ := by
  rw [mem_Icc]
  have h₁ := (abs_le.1 h).1
  have h₂ := (abs_le.1 h).2
  constructor
  · have h₃ : (-(⌈T⌉ : ℝ)) ≤ t := by linarith [Int.le_ceil T]
    have h₄ : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
    have : ((-⌈T⌉ - 1 : ℤ) : ℝ) < ⌊t⌋ + 1 := by push_cast; linarith
    have : (-⌈T⌉ - 1 : ℤ) < ⌊t⌋ + 1 := by exact_mod_cast this
    omega
  · exact (Int.floor_le_floor h₂).trans (Int.floor_le_ceil T)
theorem rpow_neg_add_one_lt {L A m z: ℝ} (hL: 0 < L) (hm: 0 < m) (hmL: 1 ≤ m * L)
    (hz : L ^ (-A) < z) : L ^ (-(A + 1)) < m * z := by
  have hsplit : L ^ (-(A + 1)) = L ^ (-A) / L := by
    rw [neg_add, Real.rpow_add hL, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hsplit, div_lt_iff₀ hL]
  have hθ0 : 0 < L ^ (-A) := by positivity
  calc L ^ (-A) ≤ L ^ (-A) * (m * L) := le_mul_of_one_le_right hθ0.le hmL
    _ < z * (m * L) := mul_lt_mul_of_pos_right hz (by positivity)
    _ = m * z * L := by ring
theorem integral_sdiff_le_of_cover {f: ℝ → ℝ} (hf: Continuous f) (hf0: ∀ t, 0 ≤ f t)
    {τ₁ τ₂ : ℝ} {S : Set ℝ} (𝒥 : Finset ℤ) {b : ℤ → ℝ} (hb0 : ∀ j ∈ 𝒥, 0 ≤ b j)
    (hcover : Set.Ioc τ₁ τ₂ \ S ⊆ ⋃ j ∈ 𝒥, Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1))
    (hpt : ∀ j ∈ 𝒥, ∀ t ∈ Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t ≤ b j) :
    ∫ t in Set.Ioc τ₁ τ₂ \ S, f t ≤ ∑ j ∈ 𝒥, b j := by
  have hint : IntegrableOn f (Set.Ioc τ₁ τ₂) :=
    hf.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeasA : ∀ j ∈ 𝒥, MeasurableSet (Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1)) :=
    fun j _ => measurableSet_Ioc.inter measurableSet_Ico
  have hdisj : Set.Pairwise (↑𝒥 : Set ℤ)
      (Function.onFun Disjoint fun j : ℤ => Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1)) := by
    intro j _ j' _ hjj'
    refine Set.disjoint_left.2 fun t ht ht' => hjj' ?_
    have h₁ : ⌊t⌋ = j := Int.floor_eq_iff.2 ⟨ht.2.1, ht.2.2⟩
    have h₂ : ⌊t⌋ = j' := Int.floor_eq_iff.2 ⟨ht'.2.1, ht'.2.2⟩
    rw [← h₁, ← h₂]
  have hunion : ⋃ j ∈ 𝒥, Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1) ⊆ Set.Ioc τ₁ τ₂ :=
    Set.iUnion₂_subset fun j _ => Set.inter_subset_left
  have hpiece : ∀ j ∈ 𝒥, ∫ t in Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t ≤ b j := by
    intro j hj
    calc ∫ t in Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t
        ≤ ∫ _t in Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), b j :=
          setIntegral_mono_on (hint.mono_set Set.inter_subset_left)
            (integrableOn_const (measure_ne_top_of_subset Set.inter_subset_right
              measure_Ico_lt_top.ne)) (hmeasA j hj) (hpt j hj)
      _ = volume.real (Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1)) * b j := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * b j := by
          refine mul_le_mul_of_nonneg_right ?_ (hb0 j hj)
          calc volume.real (Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1))
              ≤ volume.real (Set.Ico (j : ℝ) (j + 1)) :=
                measureReal_mono Set.inter_subset_right measure_Ico_lt_top.ne
            _ = 1 := by rw [Real.volume_real_Ico_of_le (by linarith)]; ring
      _ = b j := one_mul _
  calc ∫ t in Set.Ioc τ₁ τ₂ \ S, f t
      ≤ ∫ t in ⋃ j ∈ 𝒥, Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t :=
        setIntegral_mono_set (hint.mono_set hunion) (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hcover)
    _ = ∑ j ∈ 𝒥, ∫ t in Set.Ioc τ₁ τ₂ ∩ Set.Ico (j : ℝ) (j + 1), f t :=
        integral_biUnion_finset 𝒥 hmeasA hdisj fun j _ => hint.mono_set Set.inter_subset_left
    _ ≤ ∑ j ∈ 𝒥, b j := sum_le_sum hpiece
theorem one_le_of_exp_div_two_le {x P: ℝ} (hL: 1 ≤ Real.log x)
    (hP : Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P) : 1 ≤ P := by
  have h := Real.add_one_le_exp (Real.log x ^ (0.27 : ℝ))
  have : 1 ≤ Real.log x ^ (0.27 : ℝ) := Real.one_le_rpow hL (by norm_num)
  linarith
theorem norm_boxPoly_sq_le_of_twist {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ}
    {k : ℕ} {c : ℕ → ℂ} (hvlo : 0 < vlo) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hx : 0 < x) (hL : 1 ≤ Real.log x) (χ : DirichletCharacter ℂ k) {A' E κ' : ℝ}
    (hAP1 : PrimeTwistBound x A' E Cm κ') {t : ℝ} (htE : Real.log x ^ E ≤ |t|)
    (htx : |t| ≤ x ^ 3) {s : ℝ}
    (hR : ‖(R : ℂ)⁻¹ * ∑ u ∈ uR, c u * (u : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤ s) :
    ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 ≤
      (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 * s := by
  have hP1 : 1 ≤ P := one_le_of_exp_div_two_le hL hd.hP₁
  have hP0 : 0 < P := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hd.hY₁
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hd.hN₁
  have hR0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hd.hR₁
  set B := 4 * κ' * Real.log x ^ (-A')
  set Pl := ∑ p ∈ (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime, χ p * (p : ℂ) ^ ((t : ℂ) * Complex.I)
  set Rr := ∑ u ∈ uR, c u * (u : ℂ) ^ ((t : ℂ) * Complex.I)
  have hPl : ‖Pl‖ ≤ N * B := by
    have h := norm_primeTwistPoly_le hAP1 hd.hN₁ hd.hN₂ hd.hlo hd.hhi hd.hk₁ hd.hk₂ χ htE htx
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN0.le] at h
    have : ‖Pl‖ = N * (N⁻¹ * ‖Pl‖) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h hN0.le
  have hB0 : 0 ≤ B := (mul_nonneg_iff_of_pos_left hN0).1 ((norm_nonneg _).trans hPl)
  have hs0 : 0 ≤ s := le_trans (sq_nonneg _) hR
  have hR' : ‖Rr‖ ^ 2 ≤ R ^ 2 * s := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_pow] at hR
    have : ‖Rr‖ ^ 2 = R ^ 2 * ((R⁻¹) ^ 2 * ‖Rr‖ ^ 2) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have hPs := norm_smallPoly_le hP1 hvlo hd.hV hd.hsP t
  have hPNRY : P / Y * N * R ≤ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hY0]
    linarith [hd.hPNR]
  have hPNRY0 : 0 ≤ P / Y * N * R := by positivity
  have hG : ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 =
      ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 *
        ((P / Y) ^ 2 * (‖Pl‖ ^ 2 * ‖Rr‖ ^ 2)) := by
    rw [boxPoly, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring
  have h₁ : ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤
      (2 / vlo) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPs 2
  have h₂ : ‖Pl‖ ^ 2 ≤ (N * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPl 2
  have h₃ : ‖Pl‖ ^ 2 * ‖Rr‖ ^ 2 ≤ (N * B) ^ 2 * (R ^ 2 * s) :=
    mul_le_mul h₂ hR' (by positivity) (by positivity)
  have h₄ : (P / Y) ^ 2 * ((N * B) ^ 2 * (R ^ 2 * s)) = (P / Y * N * R) ^ 2 * (B ^ 2 * s) := by
    ring
  have h₅ : (P / Y * N * R) ^ 2 ≤ 4 := by nlinarith
  rw [hG]
  calc ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 *
        ((P / Y) ^ 2 * (‖Pl‖ ^ 2 * ‖Rr‖ ^ 2))
      ≤ (2 / vlo) ^ 2 * ((P / Y * N * R) ^ 2 * (B ^ 2 * s)) := by
        rw [← h₄]
        exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
          (by positivity)
    _ ≤ (2 / vlo) ^ 2 * (4 * (B ^ 2 * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₅ (by positivity))
          (by positivity)
    _ = (2 / vlo) ^ 2 * 4 * B ^ 2 * s := by ring
theorem integral_exceptional_le {x Cm CU vlo Y P N R V lo hi: ℝ} {sP uR: Finset ℕ} {k: ℕ}
    {c : ℕ → ℂ} (hvlo : 0 < vlo) (hd : BoxData x Cm CU vlo Y P N R V lo hi sP uR k c)
    (hx : 0 < x) (hL : 1 ≤ Real.log x) (χ : DirichletCharacter ℂ k) {A' E κ' : ℝ}
    (hAP1 : PrimeTwistBound x A' E Cm κ') {τ₁ τ₂ : ℝ}
    (hrange : ∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧ |τ| ≤ x ^ 3) {θ : ℝ}
    (𝒥 : Finset ℤ)
    (h𝒥 : ∀ t ∈ Set.Ioc τ₁ τ₂, θ < ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) *
      (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ → ⌊t⌋ ∈ 𝒥)
    (s : ℤ → ℝ) (hs₁ : ∀ j ∈ 𝒥, ∀ t ∈ Set.Icc (j : ℝ) (j + 1),
      ‖(R : ℂ)⁻¹ * ∑ u ∈ uR, c u * (u : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ≤ s j)
    (hs₂ : ∑ j ∈ 𝒥, s j ≤ 9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)) :
    ∫ t in Set.Ioc τ₁ τ₂ \ {t | ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) *
        (p : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ θ},
      ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c t‖ ^ 2 ≤
      (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
        (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)) := by
  have hs0 : ∀ j ∈ 𝒥, 0 ≤ s j := fun j hj =>
    le_trans (sq_nonneg _) (hs₁ j hj j ⟨le_rfl, by linarith⟩)
  have hC0 : 0 ≤ (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 := by positivity
  have hcont := (continuous_boxPoly (Y := Y) (P := P) (V := V)
    (spN := (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) (fun p hp => (hd.hsP p hp).1.pos)
    (fun p hp => (mem_filter.1 hp).2.pos)
    (fun u hu => by have := hd.huR hu; rw [mem_Ioc] at this; omega) χ c).norm.pow 2
  refine (integral_sdiff_le_of_cover hcont (fun t => pow_nonneg (norm_nonneg _) 2) 𝒥
    (fun j hj => mul_nonneg hC0 (hs0 j hj)) ?_ ?_).trans ?_
  · intro t ht
    obtain ⟨htI, htθ⟩ := ht
    simp only [Set.mem_ofPred_eq, not_le] at htθ
    exact Set.mem_biUnion (x := ⌊t⌋) (h𝒥 t htI htθ)
      ⟨htI, Int.floor_le t, Int.lt_floor_add_one t⟩
  · intro j hj t ht
    obtain ⟨htE, htx⟩ := hrange t (Set.Ioc_subset_Icc_self ht.1)
    exact norm_boxPoly_sq_le_of_twist hvlo hd hx hL χ hAP1 htE htx
      (hs₁ j hj t ⟨ht.2.1, ht.2.2.le⟩)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hs₂ hC0
theorem smallPoly_rescale (P V m: ℝ) (hP: P ≠ 0) (sP: Finset ℕ) (t: ℝ) :
    (P : ℂ)⁻¹ * ∑ p ∈ sP, ((m / V : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I) =
      (m : ℂ) * ∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  push_cast
  field_simp
theorem eventually_integral_boxPoly_le_of_twist (Cm CU vlo As: ℝ) (hvlo: 0 < vlo)
    (hCm : 0 ≤ Cm) (hAs : 0 < As) :
    ∀ᶠ x : ℝ in atTop, ∀ (Y P N R V lo hi : ℝ) (sP uR : Finset ℕ) (k : ℕ)
      (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ),
      BoxData x Cm CU vlo Y P N R V lo hi sP uR k c →
      ∀ A' E κ' : ℝ, PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
      ∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ →
        (∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧
          |τ| + 2 ≤ 2 * (x * Real.log x ^ (Cm + 2))) →
        ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2 ≤
          Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
            (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
              (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)) := by
  obtain ⟨KJ, -, hS⟩ := exists_card_exceptional_le (As + 1) (by linarith)
  filter_upwards [hS, eventually_sum_sup_normSq_le Cm CU hCm,
    eventually_exp_card_exceptional_le KJ, eventually_boxScales Cm,
    Real.tendsto_log_atTop.eventually_ge_atTop (1 / min 1 vlo)] with x hS hE8 hJ hs hLm
  intro Y P N R V lo hi sP uR k χ c hd A' E κ' hAP1 hAP2 τ₁ τ₂ h₁₂ hrange
  classical
  obtain ⟨hT₀1, -, hT₀x, hYx, -⟩ := boxScales_of hCm hd hs
  have hL : 160 ≤ Real.log x := hs.1
  have hL0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith [hs.2.1]
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hd.hP₁
  have hV0 : 0 < V := lt_of_lt_of_le hvlo hd.hV
  have hrange' : ∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧ |τ| ≤ x ^ 3 := fun τ hτ =>
    ⟨(hrange τ hτ).1, by linarith [(hrange τ hτ).2]⟩
  have hlen : τ₂ - τ₁ ≤ 4 * (x * Real.log x ^ (Cm + 2)) := by
    have h₁ := (hrange τ₁ ⟨le_rfl, h₁₂⟩).2
    have h₂ := (hrange τ₂ ⟨h₁₂, le_rfl⟩).2
    have := le_abs_self τ₂
    have := neg_abs_le τ₁
    linarith
  set Ps : ℝ → ℂ := fun τ => ∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)
    with hPs
  have hint : IntegrableOn (fun τ =>
      ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2) (Set.Ioc τ₁ τ₂) :=
    ((continuous_boxPoly (fun p hp => (hd.hsP p hp).1.pos) (fun p hp => (mem_filter.1 hp).2.pos)
      (fun u hu => by have := hd.huR hu; rw [mem_Ioc] at this; omega) χ c).norm.pow
        2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hPsm : Measurable fun τ => ‖Ps τ‖ := (measurable_dirichletSum sP _).norm
  rw [intervalIntegral.integral_of_le h₁₂, ← integral_inter_add_sdiff
    (measurableSet_le hPsm measurable_const) hint (t := {t | ‖Ps t‖ ≤ Real.log x ^ (-As)})]
  refine add_le_add ?_ ?_
  ·
    have h := setIntegral_ordinary_le sP (fun _ => (((P * V)⁻¹ : ℝ) : ℂ)) (⌊hi⌋₊ * ⌊2 * R⌋₊)
      (boxCoeff Y P ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c) h₁₂
      (θ := Real.log x ^ (-As))
    simp only [← boxPoly_eq hd χ] at h
    refine h.trans ?_
    rw [rpow_neg_sq hL0.le]
    exact mul_le_mul_of_nonneg_left (boxMeanValue_le' hCm hd hs χ h₁₂ hlen) (by positivity)
  ·
    set m := min 1 vlo with hm
    have hm0 : 0 < m := lt_min one_pos hvlo
    have hmV : m ≤ V := (min_le_right _ _).trans hd.hV
    have hmL : 1 ≤ m * Real.log x := by
      rw [div_le_iff₀ hm0] at hLm
      linarith
    set Tmax := 2 * (x * Real.log x ^ (Cm + 2)) - 2 with hTmax
    have hY₁ : x ^ (1 / 2 : ℝ) ≤ Y := by
      have : x ^ (1 / 2 : ℝ) ≤ x := Real.rpow_le_self_of_one_le (by linarith [hs.2.1])
        (by norm_num)
      have : x ≤ x * Real.exp (Real.log x ^ (0.38 : ℝ)) :=
        le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity))
      linarith [hd.hY₁]
    have hTY : Tmax ≤ Y := by
      have h4 := (boxScales_of hCm hd hs).2.1
      have hP1 : 1 ≤ P := one_le_of_exp_div_two_le (by linarith) hd.hP₁
      have : x * Real.log x ^ (Cm + 2) ≤ x * Real.log x ^ (Cm + 2) * P :=
        le_mul_of_one_le_right (by linarith) hP1
      linarith
    have hcardJ := hS Y P Tmax sP (fun _ => ((m / V : ℝ) : ℂ)) hY₁ hYx (by linarith) hTY
      hd.hP₁ hd.hP₂ (fun p hp => ⟨(hd.hsP p hp).1, (hd.hsP p hp).2.1.le, (hd.hsP p hp).2.2⟩)
      (fun p _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (div_le_one hV0).2 hmV)
    set 𝒥 := (Icc (-⌈Tmax⌉ - 1) ⌈Tmax⌉).filter fun j : ℤ =>
      ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ Tmax ∧
        Real.log x ^ (-(As + 1)) <
          ‖(P : ℂ)⁻¹ * ∑ p ∈ sP, ((m / V : ℝ) : ℂ) * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖
      with h𝒥
    have h𝒥card : (#𝒥 : ℝ) * Real.exp (-Real.log x ^ (0.95 : ℝ)) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hcardJ (Real.exp_pos _).le) hJ
    have h𝒥T : ∀ j ∈ 𝒥, |(j : ℝ)| ≤ 2 * (x * Real.log x ^ (Cm + 2)) := by
      intro j hj
      have h := (mem_Icc.1 (mem_filter.1 hj).1)
      have hc₁ : (⌈Tmax⌉ : ℝ) < Tmax + 1 := Int.ceil_lt_add_one Tmax
      have h₁ : ((-⌈Tmax⌉ - 1 : ℤ) : ℝ) ≤ j := by exact_mod_cast h.1
      have h₂ : (j : ℝ) ≤ ⌈Tmax⌉ := by exact_mod_cast h.2
      push_cast at h₁
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨s, hs₁, hs₂⟩ := hE8 κ' hAP2 R (fun u => if u ∈ uR then c u else 0) 𝒥 hd.hR₁
      hd.hR₂ (fun u => by
        by_cases hu : u ∈ uR
        · simp only [hu, ite_true]
          exact hd.hc u hu
        · simp only [hu, ite_false, norm_zero]
          positivity) h𝒥card h𝒥T
    have hRr : ∀ t : ℝ, ∑ u ∈ Ioc ⌊R⌋₊ ⌊2 * R⌋₊,
        (if u ∈ uR then c u else 0) * (u : ℂ) ^ ((t : ℂ) * Complex.I) =
          ∑ u ∈ uR, c u * (u : ℂ) ^ ((t : ℂ) * Complex.I) := by
      intro t
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, inter_eq_right.2 hd.huR]
    refine integral_exceptional_le hvlo hd hx0 (by linarith) χ hAP1 hrange' 𝒥 ?_ s
      (fun j hj t ht => by rw [← hRr t]; exact hs₁ j hj t ht) hs₂
    intro t ht htθ
    obtain ⟨-, htT⟩ := hrange t (Set.Ioc_subset_Icc_self ht)
    have htT' : |t| ≤ Tmax := by linarith
    rw [h𝒥, mem_filter]
    refine ⟨floor_mem_Icc_of_abs_le htT', t, Int.floor_le t, (Int.lt_floor_add_one t).le, htT',
      ?_⟩
    rw [smallPoly_rescale P V m hP0.ne' sP t, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hm0.le]
    exact rpow_neg_add_one_lt hL0 hm0 hmL htθ
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset MeasureTheory
theorem sum_filter_dvd_eq {Y: ℝ} {ps pl: ℕ} (hps: 0 < ps) (hpl: 0 < pl)
    (hY : ((ps * pl : ℕ) : ℝ) < Y) (G : ℕ → ℕ → ℂ) :
    ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (if ps ∣ w ∧ pl ∣ w / ps then G w (w / ps / pl) else 0) =
      ∑ u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => ps * pl * u ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊),
        G (ps * pl * u) u := by
  rw [← sum_filter]
  refine sum_nbij' (fun w => w / ps / pl) (fun u => ps * pl * u) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_Icc] at hw
    obtain ⟨⟨hw₁, hw₂⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    have hb' : w / ps / pl = b := by
      rw [hb, Nat.mul_div_cancel_left _ hpl]
    have hw : w = ps * pl * b := by
      rw [ha, Nat.mul_div_cancel_left _ hps] at hb
      rw [ha, hb]
      ring
    simp only [mem_filter, mem_Ioc, mem_Icc, hb']
    have hYw : Y ≤ w := (Nat.ceil_le.1 hw₁)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · by_contra h
      have hb1 : b ≤ 1 := by omega
      have : ((ps * pl * b : ℕ) : ℝ) ≤ ((ps * pl : ℕ) : ℝ) := by
        have := Nat.mul_le_mul_left (ps * pl) hb1
        rw [mul_one] at this
        exact_mod_cast this
      rw [← hw] at this
      linarith
    · calc b ≤ ps * pl * b := Nat.le_mul_of_pos_left b (Nat.mul_pos hps hpl)
        _ = w := hw.symm
        _ ≤ ⌊2 * Y⌋₊ := hw₂
    · rw [← hw]; exact hw₁
    · rw [← hw]; exact hw₂
  · intro u hu
    simp only [mem_filter] at hu ⊢
    refine ⟨hu.2, dvd_mul_of_dvd_left (dvd_mul_right ps pl) u, ?_⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ hps]
    exact dvd_mul_right pl u
  · intro w hw
    simp only [mem_filter] at hw
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    rw [ha, Nat.mul_div_cancel_left _ hps] at hb ⊢
    rw [hb, Nat.mul_div_cancel_left _ hpl]
    ring
  · intro u _
    rw [mul_assoc, Nat.mul_div_cancel_left _ hps, Nat.mul_div_cancel_left _ hpl]
  · intro w hw
    simp only [mem_filter] at hw
    obtain ⟨-, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hw
    have hb' : w / ps / pl = b := by rw [hb, Nat.mul_div_cancel_left _ hpl]
    have hw : w = ps * pl * b := by
      rw [ha, Nat.mul_div_cancel_left _ hps] at hb
      rw [ha, hb]
      ring
    rw [hb', ← hw]
theorem twistedSum_eq {Y: ℝ} (s sp: Finset ℕ) (hs: ∀ p ∈ s, 0 < p) (hsp: ∀ p ∈ sp, 0 < p)
    (hsmall : ∀ ps ∈ s, ∀ pl ∈ sp, ((ps * pl : ℕ) : ℝ) < Y) (ψ₁ : ℝ → ℂ)
    (hψ : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (F cf : ℕ → ℂ) (hY : 0 < Y) :
    ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ₁ (w / Y) * F w *
        ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) =
      ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ Ioc 1 ⌊2 * Y⌋₊,
        ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u := by
  have h₁ : ∀ w : ℕ, ψ₁ (w / Y) * F w *
      ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) =
      ∑ ps ∈ s, ∑ pl ∈ sp, if ps ∣ w ∧ pl ∣ w / ps then
        ψ₁ ((ps * pl * (w / ps / pl) : ℕ) / Y) * F (ps * pl * (w / ps / pl)) *
          cf (w / ps / pl) else 0 := by
    intro w
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun ps _ => ?_
    split_ifs with hps
    · rw [mul_sum, sum_filter]
      refine sum_congr rfl fun pl _ => ?_
      by_cases hpl : pl ∣ w / ps
      · rw [ite_eq_left hpl, ite_eq_left ⟨hps, hpl⟩]
        have hw : ps * pl * (w / ps / pl) = w := by
          rw [mul_assoc, Nat.mul_div_cancel' hpl, Nat.mul_div_cancel' hps]
        rw [hw]
      · rw [ite_eq_right hpl, ite_eq_right fun h => hpl h.2]
    · exact (sum_eq_zero fun pl _ => ite_eq_right fun h => hps h.1).symm
  simp_rw [h₁]
  rw [sum_comm]
  refine sum_congr rfl fun ps hps => ?_
  rw [sum_comm]
  refine sum_congr rfl fun pl hpl => ?_
  rw [sum_filter_dvd_eq (hs ps hps) (hsp pl hpl) (hsmall ps hps pl hpl)
    (fun _ u => ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u)]
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rfl
  ·
    have hψ0 : ψ₁ ((ps * pl * u : ℕ) / Y) = 0 := by
      by_contra h
      obtain ⟨h₁, h₂⟩ := hψ _ h
      apply hu
      rw [mem_Icc]
      constructor
      · exact Nat.ceil_le.2 (by rwa [le_div_iff₀ hY, one_mul] at h₁)
      · exact Nat.le_floor (by rwa [div_le_iff₀ hY] at h₂)
    rw [hψ0, zero_mul, zero_mul]
def boxIndex (p: ℕ): ℕ := Nat.log 2 (p - 1)
theorem boxIndex_eq_iff {p i: ℕ} (hp: 2 ≤ p): boxIndex p = i ↔ 2 ^ i < p ∧ p ≤ 2 ^ (i + 1) := by
  rw [boxIndex, Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by omega, by omega⟩
theorem boxIndex_lt {p N₀: ℕ} (hN₀: 1 ≤ N₀) (hp: p ≤ 2 ^ N₀): boxIndex p < N₀ := by
  rw [boxIndex]
  rcases Nat.eq_zero_or_pos (p - 1) with h | h
  · rw [h, Nat.log_zero_right]
    omega
  · exact Nat.log_lt_of_lt_pow h.ne' (by omega)
noncomputable def boxSet (N₀ k : ℕ) :
    Finset (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k)) :=
  ((range N₀ ×ˢ range N₀) ×ˢ range N₀) ×ˢ ((range k ×ˢ range k) ×ˢ univ)
theorem card_boxSet_le (N₀ k: ℕ) [NeZero k]: #(boxSet N₀ k) ≤ N₀ ^ 3 * k ^ 3 := by
  rw [boxSet, card_product, card_product, card_product, card_product, card_product,
    card_range, card_range, card_univ]
  have := OneSided.card_dirichletCharacter_le k
  calc N₀ * N₀ * N₀ * (k * k * Fintype.card (DirichletCharacter ℂ k)) ≤
      N₀ * N₀ * N₀ * (k * k * k) := by gcongr
    _ = N₀ ^ 3 * k ^ 3 := by ring
def InBox {k: ℕ} (m: ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k))
    (ps pl u : ℕ) : Prop :=
  (boxIndex ps = m.1.1.1 ∧ ps % k = m.2.1.1) ∧ boxIndex pl = m.1.1.2 ∧
    (boxIndex u = m.1.2 ∧ u % k = m.2.1.2)
instance {k : ℕ} (m : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k)) (ps pl u : ℕ) :
    Decidable (InBox m ps pl u) := by
  unfold InBox
  infer_instance
theorem phase_eq_sum_boxSet {k: ℕ} (hk: 1 ≤ k) (h: ℤ) {N₀ ps pl u: ℕ}
    (hps : boxIndex ps < N₀) (hpl : boxIndex pl < N₀) (hu : boxIndex u < N₀)
    (hcop : Nat.Coprime pl k) :
    Erdos821.Blueprint.Analytic.e (h * (ps * pl * u : ℕ) / k) =
      ∑ m ∈ boxSet N₀ k, if InBox m ps pl u then
        Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) * m.2.2 pl else 0 := by
  rw [← sum_filter]
  have hfil : (boxSet N₀ k).filter (fun m => InBox m ps pl u) =
      (({boxIndex ps} ×ˢ {boxIndex pl}) ×ˢ {boxIndex u}) ×ˢ
        (({ps % k} ×ˢ {u % k}) ×ˢ univ) := by
    ext ⟨⟨⟨i, j⟩, l⟩, ⟨⟨α, β⟩, χ⟩⟩
    rw [mem_filter]
    simp only [boxSet, InBox, mem_product, mem_range, mem_singleton, mem_univ, and_true]
    have h₁ : ps % k < k := Nat.mod_lt _ (by omega)
    have h₂ : u % k < k := Nat.mod_lt _ (by omega)
    constructor
    · rintro ⟨-, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
      exact ⟨⟨⟨⟨hps, hpl⟩, hu⟩, h₁, h₂⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  rw [hfil, singleton_product_singleton, singleton_product_singleton,
    singleton_product_singleton, sum_product, sum_singleton, sum_product, sum_singleton]
  rw [← Erdos821.P5Marked.e_eq_sum_cchi k hk h pl (ps % k * (u % k)) hcop]
  set a := ps * u
  set b := ps % k * (u % k)
  have hab : a % k = b % k := Nat.mul_mod ps u k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hdecomp : (h : ℝ) * ((ps * pl * u : ℕ) : ℝ) / k =
      (h : ℝ) * ((pl * b : ℕ) : ℝ) / k +
        ((h * pl * (((a / k : ℕ) : ℤ) - ((b / k : ℕ) : ℤ)) : ℤ) : ℝ) := by
    have ha : (a : ℝ) = ((a % k : ℕ) : ℝ) + k * ((a / k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div a k).symm
    have hb : (b : ℝ) = ((b % k : ℕ) : ℝ) + k * ((b / k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div b k).symm
    have hn : ((ps * pl * u : ℕ) : ℝ) = (pl : ℝ) * a := by
      simp only [a]
      push_cast
      ring
    have hq : ((h * pl * (((a / k : ℕ) : ℤ) - ((b / k : ℕ) : ℤ)) : ℤ) : ℝ) =
        (h : ℝ) * pl * (((a / k : ℕ) : ℝ) - ((b / k : ℕ) : ℝ)) := by
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hq, hn, ha, hab, Nat.cast_mul pl b, hb]
    field_simp
    ring
  rw [hdecomp, Erdos821.P5Marked.e_periodic]
theorem tripleSum_eq_sum_boxSet {ι: Type*} (M: Finset ι) (C: ι → ℕ → ℕ → ℕ → Prop)
    [∀ m ps pl u, Decidable (C m ps pl u)] (γ : ι → ℂ) (χ : ι → ℕ → ℂ) (s sp U : Finset ℕ)
    (Φ : ℕ → ℕ → ℕ → ℂ) :
    ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
        Φ ps pl u * ∑ m ∈ M, (if C m ps pl u then γ m * χ m pl else 0) =
      ∑ m ∈ M, γ m * ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
        if C m ps pl u then χ m pl * Φ ps pl u else 0 := by
  have h₁ : ∀ ps pl u, Φ ps pl u * ∑ m ∈ M, (if C m ps pl u then γ m * χ m pl else 0) =
      ∑ m ∈ M, γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) := by
    intro ps pl u
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs
    · ring
    · ring
  calc ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
        Φ ps pl u * ∑ m ∈ M, (if C m ps pl u then γ m * χ m pl else 0)
      = ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U, ∑ m ∈ M,
          γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) :=
        sum_congr rfl fun ps _ => sum_congr rfl fun pl _ => sum_congr rfl fun u _ => h₁ ps pl u
    _ = ∑ ps ∈ s, ∑ pl ∈ sp, ∑ m ∈ M, ∑ u ∈ U,
          γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) :=
        sum_congr rfl fun ps _ => sum_congr rfl fun pl _ => sum_comm
    _ = ∑ ps ∈ s, ∑ m ∈ M, ∑ pl ∈ sp, ∑ u ∈ U,
          γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) :=
        sum_congr rfl fun ps _ => sum_comm
    _ = ∑ m ∈ M, ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U,
          γ m * (if C m ps pl u then χ m pl * Φ ps pl u else 0) := sum_comm
    _ = _ := sum_congr rfl fun m _ => by simp only [mul_sum]
theorem ofReal_cpow_mul_I {y: ℝ} (hy: 0 < y) (s: ℝ) :
    (y : ℂ) ^ ((s : ℂ) * Complex.I) = Complex.exp (((Real.log y * s : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
  push_cast
  ring_nf
theorem div_cpow_mul_cpow {n: ℕ} (hn: 0 < n) {Y: ℝ} (hY: 0 < Y) (ξ τ: ℝ) :
    (((n : ℝ) / Y : ℝ) : ℂ) ^ ((ξ : ℂ) * Complex.I) * (n : ℂ) ^ ((τ : ℂ) * Complex.I) =
      (Y : ℂ) ^ (((-ξ : ℝ) : ℂ) * Complex.I) * (n : ℂ) ^ (((τ + ξ : ℝ) : ℂ) * Complex.I) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ : (n : ℂ) = ((n : ℝ) : ℂ) := by push_cast; rfl
  rw [e₁, ofReal_cpow_mul_I (div_pos hn' hY), ofReal_cpow_mul_I hn', ofReal_cpow_mul_I hY,
    ofReal_cpow_mul_I hn', ← Complex.exp_add, ← Complex.exp_add, Real.log_div hn'.ne' hY.ne']
  congr 1
  push_cast
  ring
theorem sum_mul_mul_sum_mul_sum (A B C: Finset ℕ) (f g h: ℕ → ℂ) (z: ℂ) :
    (∑ a ∈ A, f a) * (z * ((∑ b ∈ B, g b) * ∑ c ∈ C, h c)) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a * (z * (g b * h c)) := by
  rw [Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
theorem boxPoly_eq_tripleSum {Y P V: ℝ} (hP: P ≠ 0) (sP spN uR: Finset ℕ) {k: ℕ}
    (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) :
    boxPoly Y P V sP spN uR χ c τ =
      (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (c u * ((ps * pl * u : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) := by
  rw [boxPoly, sum_mul_mul_sum_mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun ps _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun pl _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Nat.cast_mul (ps * pl) u, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP
  push_cast
  field_simp
theorem integral_tripleSum {A B C: Finset ℕ} {f: ℕ → ℕ → ℕ → ℝ → ℂ}
    (hf : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Integrable (f a b c)) :
    ∫ ξ, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, f a b c ξ = ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∫ ξ, f a b c ξ := by
  rw [integral_finsetSum _ fun a ha => integrable_finsetSum _ fun b hb =>
    integrable_finsetSum _ fun c hc => hf a ha b hb c hc]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ fun b hb => integrable_finsetSum _ fun c hc => hf a ha b hb c hc]
  refine sum_congr rfl fun b hb => ?_
  rw [integral_finsetSum _ fun c hc => hf a ha b hb c hc]
theorem boxSum_eq_integral {a: ℝ → ℂ} (ha: Integrable a) {ψ₁: ℝ → ℂ}
    (hrep : ∀ y : ℝ, 0 < y →
      ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    {Y P V : ℝ} (hY : 0 < Y) (hP : P ≠ 0) {sP spN uR : Finset ℕ} (hsP : ∀ n ∈ sP, 0 < n)
    (hspN : ∀ n ∈ spN, 0 < n) (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ) (σ t : ℝ) :
    (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
          (c u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) =
      ∫ ξ, a ξ * (Y : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
        boxPoly Y P V sP spN uR χ c (t + σ + 2 * Real.pi * ξ) := by
  have hterm : ∀ (z : ℂ) (n : ℕ), 0 < n → Integrable fun ξ : ℝ =>
      z * (a ξ * ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    intro z n hn
    refine Integrable.const_mul ?_ z
    have hcont : Continuous fun ξ : ℝ =>
        ((n / Y : ℝ) : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
      simp_rw [ofReal_cpow_mul_I (div_pos (Nat.cast_pos.2 hn) hY)]
      fun_prop
    have h := ha.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ => by
        rw [ofReal_cpow_mul_I (div_pos (Nat.cast_pos.2 hn) hY), Complex.norm_exp_ofReal_mul_I])
    simpa only [mul_comm] using h
  have hn : ∀ ps ∈ sP, ∀ pl ∈ spN, ∀ u ∈ uR, 0 < ps * pl * u := fun ps hps pl hpl u hu =>
    Nat.mul_pos (Nat.mul_pos (hsP ps hps) (hspN pl hpl)) (huR u hu)
  have h₁ : (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR,
        χ pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
          (c u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) =
      ∑ ps ∈ sP, ∑ pl ∈ spN, ∑ u ∈ uR, ∫ ξ,
        ((((Y * V)⁻¹ : ℝ) : ℂ) * χ pl * c u *
          ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I)) *
        (a ξ * ((((ps * pl * u : ℕ) : ℝ) / Y : ℝ) : ℂ) ^
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sum]
    refine sum_congr rfl fun ps hps => ?_
    rw [mul_sum]
    refine sum_congr rfl fun pl hpl => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [integral_const_mul, ← hrep _ (div_pos (by exact_mod_cast hn ps hps pl hpl u hu) hY)]
    ring
  rw [h₁]
  have h₂ : ∀ ps ∈ sP, ∀ pl ∈ spN, ∀ u ∈ uR, Integrable fun ξ : ℝ =>
      ((((Y * V)⁻¹ : ℝ) : ℂ) * χ pl * c u *
          ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I)) *
        (a ξ * ((((ps * pl * u : ℕ) : ℝ) / Y : ℝ) : ℂ) ^
          (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) :=
    fun ps hps pl hpl u hu => hterm _ _ (hn ps hps pl hpl u hu)
  rw [← integral_tripleSum h₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [boxPoly_eq_tripleSum hP]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun ps hps => sum_congr rfl fun pl hpl => sum_congr rfl fun u hu => ?_
  have h₃ := div_cpow_mul_cpow (hn ps hps pl hpl u hu) hY (2 * Real.pi * ξ) (t + σ)
  push_cast at h₃ ⊢
  rw [show ((t : ℂ) + σ + 2 * Real.pi * ξ) = (t + σ + 2 * Real.pi * ξ) by ring]
  linear_combination ((Y : ℂ)⁻¹ * (V : ℂ)⁻¹ * χ pl * c u * a ξ) * h₃
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset MeasureTheory
theorem sum_ite_and_three (s sp U: Finset ℕ) (A B C: ℕ → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred C] (f : ℕ → ℕ → ℕ → ℂ) :
    ∑ ps ∈ s, ∑ pl ∈ sp, ∑ u ∈ U, (if (A ps ∧ B pl ∧ C u) then f ps pl u else 0) =
      ∑ ps ∈ s.filter A, ∑ pl ∈ sp.filter B, ∑ u ∈ U.filter C, f ps pl u := by
  rw [sum_filter]
  refine sum_congr rfl fun ps _ => ?_
  by_cases hA : A ps
  · rw [ite_eq_left hA, sum_filter]
    refine sum_congr rfl fun pl _ => ?_
    by_cases hB : B pl
    · rw [ite_eq_left hB, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      by_cases hC : C u
      · rw [ite_eq_left ⟨hA, hB, hC⟩, ite_eq_left hC]
      · rw [ite_eq_right fun h => hC h.2.2, ite_eq_right hC]
    · rw [ite_eq_right hB]
      exact sum_eq_zero fun u _ => ite_eq_right fun h => hB h.2.1
  · rw [ite_eq_right hA]
    exact sum_eq_zero fun pl _ => sum_eq_zero fun u _ => ite_eq_right fun h => hA h.1
noncomputable def boxTerm (Y V : ℝ) (s sp : Finset ℕ) {k : ℕ} (cf : ℕ → ℂ) (ψ₁ : ℝ → ℂ)
    (σ : ℝ) (m : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k)) (t : ℝ) : ℂ :=
  (((Y * V)⁻¹ : ℝ) : ℂ) *
    ∑ ps ∈ s.filter (fun p => boxIndex p = m.1.1.1 ∧ p % k = m.2.1.1),
      ∑ pl ∈ sp.filter (fun p => boxIndex p = m.1.1.2),
        ∑ u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = m.1.2 ∧ u % k = m.2.1.2),
          m.2.2 pl * (ψ₁ ((ps * pl * u : ℕ) / Y) *
            (cf u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I)))
theorem continuous_boxTerm {Y V: ℝ} {s sp: Finset ℕ} (hs: ∀ p ∈ s, 0 < p)
    (hsp : ∀ p ∈ sp, 0 < p) {k : ℕ} (cf : ℕ → ℂ) (ψ₁ : ℝ → ℂ) (σ : ℝ)
    (m : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k)) :
    Continuous (boxTerm Y V s sp cf ψ₁ σ m) := by
  unfold boxTerm
  refine continuous_const.mul (continuous_finsetSum _ fun ps hps => continuous_finsetSum _
    fun pl hpl => continuous_finsetSum _ fun u hu => continuous_const.mul
      (continuous_const.mul (continuous_const.mul ?_)))
  have hn : ps * pl * u ≠ 0 := by
    have h₁ := hs ps (mem_filter.1 hps).1
    have h₂ := hsp pl (mem_filter.1 hpl).1
    have h₃ : 1 < u := (mem_Ioc.1 (mem_filter.1 hu).1).1
    positivity
  simp_rw [OneSided.natCast_cpow_mul_I hn]
  fun_prop
theorem twistedPoly_eq_sum_boxTerm {Y V: ℝ} (hY: 0 < Y) (s sp: Finset ℕ)
    (hs : ∀ p ∈ s, 0 < p) (hsp : ∀ p ∈ sp, 0 < p)
    (hsmall : ∀ ps ∈ s, ∀ pl ∈ sp, ((ps * pl : ℕ) : ℝ) < Y) (ψ₁ : ℝ → ℂ)
    (hψ : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) (cf : ℕ → ℂ) (σ : ℝ) {k : ℕ} (hk : 1 ≤ k) (h : ℤ)
    {N₀ : ℕ} (hN₀s : ∀ p ∈ s, boxIndex p < N₀) (hN₀sp : ∀ p ∈ sp, boxIndex p < N₀)
    (hN₀U : ∀ u ∈ Ioc 1 ⌊2 * Y⌋₊, boxIndex u < N₀) (hcop : ∀ p ∈ sp, Nat.Coprime p k)
    (t : ℝ) :
    twistedPoly Y (fun w => ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * ((V⁻¹ : ℝ) : ℂ) *
        ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl)) h k t =
      ∑ m ∈ boxSet N₀ k, Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) *
        boxTerm Y V s sp cf ψ₁ σ m t := by
  set F : ℕ → ℂ := fun w => (w : ℂ) ^ ((σ : ℂ) * Complex.I) *
    Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) * (w : ℂ) ^ ((t : ℂ) * Complex.I)
  have h₁ : twistedPoly Y (fun w => ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) *
      ((V⁻¹ : ℝ) : ℂ) * ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps),
        cf (w / ps / pl)) h k t =
      (((Y * V)⁻¹ : ℝ) : ℂ) * ∑ w ∈ Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, ψ₁ (w / Y) * F w *
        ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ sp.filter (· ∣ w / ps), cf (w / ps / pl) := by
    rw [twistedPoly, mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [F]
    push_cast
    ring
  rw [h₁, twistedSum_eq s sp hs hsp hsmall ψ₁ hψ F cf hY]
  have h₂ : ∀ ps ∈ s, ∀ pl ∈ sp, ∀ u ∈ Ioc 1 ⌊2 * Y⌋₊,
      ψ₁ ((ps * pl * u : ℕ) / Y) * F (ps * pl * u) * cf u =
        (ψ₁ ((ps * pl * u : ℕ) / Y) *
          (cf u * ((ps * pl * u : ℕ) : ℂ) ^ (((t + σ : ℝ) : ℂ) * Complex.I))) *
        ∑ m ∈ boxSet N₀ k, (if InBox m ps pl u then
          Erdos821.P5Marked.cchi k h m.2.2 (m.2.1.1 * m.2.1.2) * m.2.2 pl else 0) := by
    intro ps hps pl hpl u hu
    rw [← phase_eq_sum_boxSet hk h (hN₀s ps hps) (hN₀sp pl hpl) (hN₀U u hu) (hcop pl hpl)]
    have hn : ((ps * pl * u : ℕ) : ℂ) ≠ 0 := by
      have h₃ : 1 < u := (mem_Ioc.1 hu).1
      have : ps * pl * u ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (hs ps hps).ne'
        (hsp pl hpl).ne') (by omega)
      exact_mod_cast this
    simp only [F, Erdos821.Blueprint.Analytic.e]
    rw [show ((t + σ : ℝ) : ℂ) * Complex.I = (σ : ℂ) * Complex.I + (t : ℂ) * Complex.I by
      push_cast; ring, Complex.cpow_add _ _ hn]
    push_cast
    ring_nf
  rw [sum_congr rfl fun ps hps => sum_congr rfl fun pl hpl => sum_congr rfl fun u hu =>
    h₂ ps hps pl hpl u hu, tripleSum_eq_sum_boxSet, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [boxTerm, ← sum_ite_and_three]
  unfold InBox
  ring
theorem spareBox_eq {A B: ℝ} (hB: 0 ≤ B) (j: ℕ) :
    ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter (fun p => boxIndex p = j) =
      (Ioc ⌊max ((2 : ℝ) ^ j) A⌋₊ ⌊min (2 * (2 : ℝ) ^ j) B⌋₊).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨⟨hpB, hp, hAp⟩, hj⟩
    obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hp.two_le).1 hj
    refine ⟨⟨(Nat.floor_lt (by positivity)).2 (max_lt (by exact_mod_cast h₁) hAp),
      Nat.le_floor (le_min (by rw [pow_succ] at h₂; exact_mod_cast (by linarith : p ≤ 2 * 2 ^ j))
        ?_)⟩, hp⟩
    · exact (Nat.le_floor_iff hB).1 hpB
  · rintro ⟨⟨h₁, h₂⟩, hp⟩
    have h₁' := (Nat.floor_lt (by positivity)).1 h₁
    have h₂' := (Nat.le_floor_iff (le_min (by positivity) hB)).1 h₂
    refine ⟨⟨Nat.le_floor (h₂'.trans (min_le_right _ _)), hp, lt_of_le_of_lt (le_max_right _ _)
      h₁'⟩, (boxIndex_eq_iff hp.two_le).2 ⟨?_, ?_⟩⟩
    · exact_mod_cast lt_of_le_of_lt (le_max_left _ _) h₁'
    · have : (p : ℝ) ≤ 2 * 2 ^ j := h₂'.trans (min_le_left _ _)
      rw [pow_succ]
      exact_mod_cast (by linarith : (p : ℝ) ≤ 2 ^ j * 2)
structure TupleFacts (c Cm x : ℝ) : Prop where
  box : BoxScales Cm x
  m47 : 8 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  m22 : 8 * Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  m36 : 2 * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
    Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  mCm : 2 * Real.log x ^ Cm ≤ Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20)
  big : 28 ≤ Real.log x
theorem eventually_tupleFacts {c: ℝ} (hc: 0 < c) (Cm: ℝ) :
    ∀ᶠ x : ℝ in atTop, TupleFacts c Cm x := by
  filter_upwards [eventually_boxScales Cm,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.47) (by norm_num) hc 8,
    eventually_mul_exp_div_le_margin hc 8,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.36) (by norm_num) hc 2,
    eventually_mul_rpow_mul_exp_le_exp (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 0.5) Cm 2,
    eventually_mul_exp_rpow_le_margin (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num) hc 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 28]
    with x hbox h47 h22 h36 hk₁ hk₂ hL
  refine ⟨hbox, h47, h22, h36, ?_, hL⟩
  rw [Real.rpow_zero] at hk₁
  have : 2 * Real.log x ^ Cm ≤ 2 * Real.log x ^ Cm * Real.exp 1 :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
  linarith
theorem norm_boxPoly_le {Y P V: ℝ} (hY: 0 < Y) (hP: 0 < P) (hV: 0 < V)
    {sP spN uR : Finset ℕ} (hsP : ∀ n ∈ sP, 0 < n) (hspN : ∀ n ∈ spN, 0 < n)
    (huR : ∀ n ∈ uR, 0 < n) {k : ℕ} (χ : DirichletCharacter ℂ k) (c : ℕ → ℂ) (τ : ℝ) :
    ‖boxPoly Y P V sP spN uR χ c τ‖ ≤
      (#sP * (P * V)⁻¹) * (P / Y * (#spN * ∑ u ∈ uR, ‖c u‖)) := by
  rw [boxPoly, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h₁ : ‖∑ p ∈ sP, (((P * V)⁻¹ : ℝ) : ℂ) * (p : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      #sP * (P * V)⁻¹ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (hsP p hp), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    simp
  have h₂ : ‖∑ p ∈ spN, χ p * (p : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ #spN := by
    refine (norm_sum_le _ _).trans ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun p hp => ?_
    rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (hspN p hp), mul_one, Nat.cast_one]
    exact DirichletCharacter.norm_le_one χ _
  have h₃ : ‖∑ u ∈ uR, c u * (u : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ ∑ u ∈ uR, ‖c u‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u hu => ?_))
    rw [norm_mul, norm_natCast_cpow_ofReal_mul_I (huR u hu), mul_one]
  gcongr
theorem floor_two_pow (l: ℕ) :
    ⌊(2 : ℝ) ^ l⌋₊ = 2 ^ l ∧ ⌊2 * (2 : ℝ) ^ l⌋₊ = 2 ^ (l + 1) := by
  constructor
  · exact_mod_cast Nat.floor_natCast (2 ^ l)
  · rw [pow_succ, mul_comm]
    exact_mod_cast Nat.floor_natCast (2 ^ l * 2)
theorem boxData_of_mem {x c Cm CU vlo: ℝ} (hc: 0 < c) (hf: TupleFacts c Cm x)
    {s : Finset ℕ} {V A B Y : ℝ} {cf : ℕ → ℂ} {k : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hV : vlo ≤ V) (hA : Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) ≤ A)
    (hB : B ≤ x * Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)))
    (hcf : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x ^ 2 → ‖cf u‖ ≤ Real.log x ^ CU)
    (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)))
    (hk₁ : 1 ≤ k) (hk₂ : (k : ℝ) ≤ Real.log x ^ Cm) {i j l α β ps pl u : ℕ}
    (hps : ps ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α))
    (hpl : pl ∈ ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter
      (fun p => boxIndex p = j))
    (hu : u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β))
    (hn₁ : Y ≤ ((ps * pl * u : ℕ) : ℝ)) (hn₂ : ((ps * pl * u : ℕ) : ℝ) ≤ 2 * Y) :
    BoxData x Cm CU vlo Y (2 ^ i) (2 ^ j) (2 ^ l) V (max (2 ^ j) A) (min (2 * 2 ^ j) B)
      (s.filter (fun p => boxIndex p = i ∧ p % k = α))
      ((Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β)) k cf := by
  have hL : 28 ≤ Real.log x := hf.big
  have hx0 : 0 < x := by linarith [hf.box.2.1]
  set e := Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) with he
  have he0 : 0 < e := Real.exp_pos _
  have hBx : B ≤ x / e := by
    rw [div_eq_mul_inv, he, ← Real.exp_neg]
    exact hB
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  obtain ⟨hps₁, hps₂⟩ := mem_filter.1 hps
  obtain ⟨hpsP, hpsl, hpsu⟩ := hs ps hps₁
  obtain ⟨hpsi₁, hpsi₂⟩ := (boxIndex_eq_iff hpsP.two_le).1 hps₂.1
  obtain ⟨hpl₁, hpl₂⟩ := mem_filter.1 hpl
  obtain ⟨hplB, hplP, hplA⟩ := mem_filter.1 hpl₁
  obtain ⟨hplj₁, hplj₂⟩ := (boxIndex_eq_iff hplP.two_le).1 hpl₂
  obtain ⟨hu₁, hu₂⟩ := mem_filter.1 hu
  have hu2 : 2 ≤ u := (mem_Ioc.1 hu₁).1
  obtain ⟨hul₁, hul₂⟩ := (boxIndex_eq_iff hu2).1 hu₂.1
  have hBpl : (pl : ℝ) ≤ B := (Nat.le_floor_iff (by
    by_contra h
    push Not at h
    rw [Nat.floor_of_nonpos h.le] at hplB
    have := hplP.two_le
    simp_all)).1 (mem_Iic.1 hplB)
  have rps₁ : (2 : ℝ) ^ i < ps := by exact_mod_cast hpsi₁
  have rps₂ : (ps : ℝ) ≤ 2 * 2 ^ i := by rw [pow_succ] at hpsi₂; exact_mod_cast (by omega)
  have rpl₁ : (2 : ℝ) ^ j < pl := by exact_mod_cast hplj₁
  have rpl₂ : (pl : ℝ) ≤ 2 * 2 ^ j := by rw [pow_succ] at hplj₂; exact_mod_cast (by omega)
  have ru₁ : (2 : ℝ) ^ l < u := by exact_mod_cast hul₁
  have ru₂ : (u : ℝ) ≤ 2 * 2 ^ l := by rw [pow_succ] at hul₂; exact_mod_cast (by omega)
  have hn : ((ps * pl * u : ℕ) : ℝ) = ps * pl * u := by push_cast; ring
  rw [hn] at hn₁ hn₂
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hN0 : (0 : ℝ) < 2 ^ j := by positivity
  have hR0 : (0 : ℝ) < 2 ^ l := by positivity
  have h27 : 1 ≤ Real.exp (Real.log x ^ (0.27 : ℝ)) := Real.one_le_exp (by positivity)
  have hP1 : (1 : ℝ) ≤ 2 * 2 ^ i := by
    have : (2 : ℝ) ≤ ps := by exact_mod_cast hpsP.two_le
    linarith
  have hPNR : (2 : ℝ) ^ i * 2 ^ j * 2 ^ l ≤ 2 * Y := by
    have : (2 : ℝ) ^ i * 2 ^ j * 2 ^ l ≤ ps * pl * u := by gcongr
    linarith
  have hY8 : Y ≤ 8 * (2 ^ i * 2 ^ j * 2 ^ l) := by
    have : (ps : ℝ) * pl * u ≤ (2 * 2 ^ i) * (2 * 2 ^ j) * (2 * 2 ^ l) := by gcongr
    linarith
  have hNe : e / 2 ≤ 2 ^ j := by linarith
  have hYx : Y ≤ x ^ 2 / 16 := by
    have h := hf.box.2.2.2.1
    have : x * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x * (x / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    nlinarith
  refine ⟨hY₁, hY₂, by linarith, by linarith, ?_, ?_, le_max_left _ _, min_le_left _ _, ?_, ?_,
    hPNR, hV, hk₁, hk₂, ?_, ?_, ?_⟩
  ·
    linarith [hf.m22, Real.exp_pos (Real.log x / Real.log (Real.log x) ^ 22)]
  ·
    have : x / e ≤ x := div_le_self hx0.le (by rw [he]; exact Real.one_le_exp (by positivity))
    linarith
  ·
    have hPe : (2 : ℝ) ^ i ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) := by linarith
    have hNx : (2 : ℝ) ^ j ≤ x / e := by linarith
    have h3638 : Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ Real.exp (Real.log x ^ (0.38 : ℝ)) :=
      Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have h₁ : x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤
        8 * (Real.exp (Real.log x ^ (0.36 : ℝ)) * (x / e) * 2 ^ l) := by
      calc x * Real.exp (Real.log x ^ (0.36 : ℝ)) ≤ x * Real.exp (Real.log x ^ (0.38 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3638 hx0.le
        _ ≤ 8 * (2 ^ i * 2 ^ j * 2 ^ l) := hY₁.trans hY8
        _ ≤ 8 * (Real.exp (Real.log x ^ (0.36 : ℝ)) * (x / e) * 2 ^ l) := by gcongr
    have h₂ : e ≤ 8 * 2 ^ l := by
      have hpos : 0 < x * Real.exp (Real.log x ^ (0.36 : ℝ)) := by positivity
      have : x * Real.exp (Real.log x ^ (0.36 : ℝ)) * e ≤
          x * Real.exp (Real.log x ^ (0.36 : ℝ)) * (8 * 2 ^ l) := by
        have := mul_le_mul_of_nonneg_right h₁ he0.le
        field_simp at this ⊢
        linarith
      exact le_of_mul_le_mul_left this hpos
    linarith [hf.m22, Real.exp_pos (Real.log x / Real.log (Real.log x) ^ 22)]
  ·
    have h₁ : (2 : ℝ) ^ l * (e / 4) ≤ 2 * Y := by
      calc (2 : ℝ) ^ l * (e / 4) = (1 / 2) * (e / 2) * 2 ^ l := by ring
        _ ≤ 2 ^ i * 2 ^ j * 2 ^ l := by
            gcongr
            linarith
        _ ≤ 2 * Y := hPNR
    have h₂ : 2 * Y ≤ 2 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) := by linarith
    have h₃ : 8 * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ e := hf.m47
    have h₄ : (2 : ℝ) ^ l * e ≤ 8 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) := by linarith
    have h₅ : 8 * x * Real.exp (Real.log x ^ (0.47 : ℝ)) ≤ x * e := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) he0
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
    have hpP := (hs p hp₁).1
    obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hpP.two_le).1 hp₂.1
    refine ⟨hpP, by exact_mod_cast h₁, ?_⟩
    rw [pow_succ] at h₂
    exact_mod_cast (by omega : p ≤ 2 * 2 ^ i)
  · intro v hv
    obtain ⟨hv₁, hv₂⟩ := mem_filter.1 hv
    have hv2 : 2 ≤ v := (mem_Ioc.1 hv₁).1
    obtain ⟨h₁, h₂⟩ := (boxIndex_eq_iff hv2).1 hv₂.1
    rw [(floor_two_pow l).1, (floor_two_pow l).2, mem_Ioc]
    exact ⟨h₁, h₂⟩
  · intro v hv
    obtain ⟨hv₁, -⟩ := mem_filter.1 hv
    obtain ⟨hv₁, hv₂⟩ := mem_Ioc.1 hv₁
    refine hcf v hv₁.le ?_
    have : (v : ℝ) ≤ 2 * Y := (Nat.cast_le.2 hv₂).trans (Nat.floor_le (by linarith))
    have : 0 ≤ x ^ 2 := by positivity
    linarith
def BoxTwistBound (x Cm CU vlo As: ℝ): Prop :=
  ∀ (Y P N R V lo hi : ℝ) (sP uR : Finset ℕ) (k : ℕ) (χ : DirichletCharacter ℂ k)
    (c : ℕ → ℂ), BoxData x Cm CU vlo Y P N R V lo hi sP uR k c →
    ∀ A' E κ' : ℝ, PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
    ∀ τ₁ τ₂ : ℝ, τ₁ ≤ τ₂ →
      (∀ τ ∈ Set.Icc τ₁ τ₂, Real.log x ^ E ≤ |τ| ∧
        |τ| + 2 ≤ 2 * (x * Real.log x ^ (Cm + 2))) →
      ∫ τ in τ₁..τ₂, ‖boxPoly Y P V sP ((Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime) uR χ c τ‖ ^ 2 ≤
        Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4))
theorem eventually_boxTwistBound (Cm CU vlo As: ℝ) (hvlo: 0 < vlo) (hCm: 0 ≤ Cm)
    (hAs : 0 < As) : ∀ᶠ x : ℝ in atTop, BoxTwistBound x Cm CU vlo As :=
  eventually_integral_boxPoly_le_of_twist Cm CU vlo As hvlo hCm hAs
theorem norm_ofReal_cpow_mul_I {Y: ℝ} (hY: 0 < Y) (s: ℝ) :
    ‖(Y : ℂ) ^ ((s : ℂ) * Complex.I)‖ = 1 := by
  rw [ofReal_cpow_mul_I hY, Complex.norm_exp_ofReal_mul_I]
theorem integral_sq_le_of_separated {L K KA At Cf E₁ E₂ Mb Y σ t₁ t₂: ℝ} {a: ℝ → ℂ}
    (hai : Integrable a) (ha₁ : (∫ ξ, ‖a ξ‖) ≤ L ^ K)
    (hat : (∫ ξ in {ξ : ℝ | L ^ Cf < |ξ|}, ‖a ξ‖) ≤ KA * L ^ (-At)) {G : ℝ → ℂ}
    (hGc : Continuous G) (hMb : ∀ τ, ‖G τ‖ ≤ Mb) (hY : 0 < Y) {J : ℝ → ℂ}
    (hJ : ∀ t, J t = ∫ ξ, a ξ * (Y : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
      G (t + σ + 2 * Real.pi * ξ)) (h₁₂ : t₁ ≤ t₂) (hE₁0 : 0 ≤ E₁) (hE₂0 : 0 ≤ E₂)
    (hE₁ : ∀ ξ : ℝ, |ξ| ≤ L ^ Cf →
      ∫ τ in t₁ + (σ + 2 * Real.pi * ξ)..t₂ + (σ + 2 * Real.pi * ξ), ‖G τ‖ ^ 2 ≤ E₁)
    (hE₂ : ∀ ξ : ℝ,
      ∫ τ in t₁ + (σ + 2 * Real.pi * ξ)..t₂ + (σ + 2 * Real.pi * ξ), ‖G τ‖ ^ 2 ≤ E₂) :
    ∫ t in t₁..t₂, ‖J t‖ ^ 2 ≤ L ^ K * (E₁ * L ^ K + E₂ * (KA * L ^ (-At))) := by
  have hh : Continuous (Function.uncurry fun ξ τ => ‖G (τ + (σ + 2 * Real.pi * ξ))‖) := by
    have : Continuous fun p : ℝ × ℝ => p.2 + (σ + 2 * Real.pi * p.1) := by fun_prop
    exact (hGc.comp this).norm
  have hen := integral_sq_le_of_le_integral_split (c := 1) (M := Mb) (R := L ^ Cf)
    (h := fun ξ τ => ‖G (τ + (σ + 2 * Real.pi * ξ))‖) h₁₂ hai.norm (fun ξ => norm_nonneg _)
    hh (fun _ _ => norm_nonneg _) (fun ξ τ => hMb _) hE₁0 (E₂ := E₂)
    (fun ξ hξ => by
      rw [intervalIntegral.integral_comp_add_right (fun τ => ‖G τ‖ ^ 2)]
      exact hE₁ ξ hξ)
    (fun ξ => by
      rw [intervalIntegral.integral_comp_add_right (fun τ => ‖G τ‖ ^ 2)]
      exact hE₂ ξ)
    (F := fun t => ‖J t‖) (fun _ => norm_nonneg _) (fun t => by
      rw [hJ, one_mul]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun ξ => ?_)))
      dsimp only
      rw [norm_mul, norm_mul, norm_ofReal_cpow_mul_I hY, mul_one, add_assoc])
  refine hen.trans ?_
  have hW0 : 0 ≤ ∫ ξ, ‖a ξ‖ := integral_nonneg fun ξ => norm_nonneg _
  have htail0 : 0 ≤ ∫ ξ in {ξ : ℝ | L ^ Cf < |ξ|}, ‖a ξ‖ :=
    setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
      fun ξ _ => norm_nonneg _
  rw [one_pow, one_mul]
  gcongr
  exact hW0.trans ha₁
theorem boxTerm_eq_integral {a: ℝ → ℂ} (hai: Integrable a) {ψ₁: ℝ → ℂ}
    (harep : ∀ y : ℝ, 0 < y →
      ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    {Y V : ℝ} (hY : 0 < Y) (s sp spN : Finset ℕ) {k : ℕ} (cf : ℕ → ℂ) (σ : ℝ)
    (i j l α β : ℕ) (χ : DirichletCharacter ℂ k)
    (hsp : sp.filter (fun p => boxIndex p = j) = spN)
    (hsm : ∀ n ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α), 0 < n)
    (hspN : ∀ n ∈ spN, 0 < n)
    (hUm : ∀ n ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β), 0 < n)
    (t : ℝ) :
    boxTerm Y V s sp cf ψ₁ σ (((i, j), l), ((α, β), χ)) t =
      ∫ ξ, a ξ * (Y : ℂ) ^ (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) *
        boxPoly Y (2 ^ i) V (s.filter (fun p => boxIndex p = i ∧ p % k = α)) spN
          ((Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β)) χ cf
          (t + σ + 2 * Real.pi * ξ) := by
  unfold boxTerm
  rw [hsp]
  exact boxSum_eq_integral hai harep hY (by positivity) hsm hspN hUm χ cf σ t
theorem integral_boxTerm_le {x c Cm Cf CU vlo As K KA At: ℝ} (hc: 0 < c) (hvlo: 0 < vlo)
    (hCm : 0 ≤ Cm) (hf : TupleFacts c Cm x) (hB2 : BoxTwistBound x Cm CU vlo As)
    {A' E κ' : ℝ} (hAP1 : PrimeTwistBound x A' E Cm κ') (hAP2 : IntegerKernelBound x Cm κ')
    {ψ₁ : ℝ → ℂ} {a : ℝ → ℂ} (hai : Integrable a) (ha₁ : (∫ ξ, ‖a ξ‖) ≤ Real.log x ^ K)
    (harep : ∀ y : ℝ, 0 < y →
      ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))
    (hat : (∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖) ≤ KA * Real.log x ^ (-At))
    {s : Finset ℕ} {V A B : ℝ} {cf : ℕ → ℂ} {Y σ : ℝ} {k : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ)))
    (hV : vlo ≤ V) (hA : Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) ≤ A)
    (hB : B ≤ x * Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)))
    (hcf : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x ^ 2 → ‖cf u‖ ≤ Real.log x ^ CU)
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2)
    (hY₁ : x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y)
    (hY₂ : Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)))
    (hk₁ : 1 ≤ k) (hk₂ : (k : ℝ) ≤ Real.log x ^ Cm) {t₁ t₂ : ℝ} (h₁₂ : t₁ ≤ t₂)
    (hlen : t₂ - t₁ ≤ 4 * (x * Real.log x ^ (Cm + 2)))
    (hrange : ∀ t ∈ Set.Icc t₁ t₂, ∀ ξ : ℝ, |ξ| ≤ Real.log x ^ Cf →
      Real.log x ^ E ≤ |t + (σ + 2 * Real.pi * ξ)| ∧
        |t + (σ + 2 * Real.pi * ξ)| + 2 ≤ 2 * (x * Real.log x ^ (Cm + 2)))
    (m : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × DirichletCharacter ℂ k)) :
    ∫ t in t₁..t₂, ‖boxTerm Y V s ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p) cf ψ₁ σ m t‖
        ^ 2 ≤
      Real.log x ^ K * ((Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4))) * Real.log x ^ K +
        (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5) * (KA * Real.log x ^ (-At))) := by
  obtain ⟨⟨⟨i, j⟩, l⟩, ⟨⟨α, β⟩, χ⟩⟩ := m
  have hx0 : 0 < x := by linarith [hf.box.2.1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  have hL0 : 0 < Real.log x := by linarith [hf.big]
  by_cases hrel : ∃ ps ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α),
      ∃ pl ∈ ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p).filter (fun p => boxIndex p = j),
      ∃ u ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β),
        ψ₁ ((ps * pl * u : ℕ) / Y) ≠ 0
  · obtain ⟨ps, hps, pl, hpl, u, hu, hψ0⟩ := hrel
    obtain ⟨hn₁, hn₂⟩ := hψs _ hψ0
    rw [le_div_iff₀ hY0, one_mul] at hn₁
    rw [div_le_iff₀ hY0] at hn₂
    have hd := boxData_of_mem (CU := CU) hc hf hs hV hA hB hcf hY₁ hY₂ hk₁ hk₂ hps hpl hu hn₁
      hn₂
    have hB0 : 0 ≤ B := by
      have hpl' := mem_filter.1 (mem_filter.1 hpl).1
      have h := mem_Iic.1 hpl'.1
      by_contra hneg
      push Not at hneg
      rw [Nat.floor_of_nonpos hneg.le] at h
      have := hpl'.2.1.two_le
      omega
    have hsmpos : ∀ n ∈ s.filter (fun p => boxIndex p = i ∧ p % k = α), 0 < n :=
      fun n hn => (hd.hsP n hn).1.pos
    have hspNpos : ∀ n ∈ (Ioc ⌊max ((2 : ℝ) ^ j) A⌋₊ ⌊min (2 * (2 : ℝ) ^ j) B⌋₊).filter
        Nat.Prime, 0 < n := fun n hn => (mem_filter.1 hn).2.pos
    have hUmpos : ∀ n ∈ (Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β),
        0 < n := fun n hn => by
      have := (mem_Ioc.1 (mem_filter.1 hn).1).1
      omega
    have hP0 : (0 : ℝ) < 2 ^ i := by positivity
    refine integral_sq_le_of_separated (L := Real.log x) (K := K) (KA := KA) (At := At)
      (Cf := Cf) (Y := Y) (σ := σ) (t₁ := t₁) (t₂ := t₂)
      (G := boxPoly Y (2 ^ i) V (s.filter (fun p => boxIndex p = i ∧ p % k = α))
        ((Ioc ⌊max ((2 : ℝ) ^ j) A⌋₊ ⌊min (2 * (2 : ℝ) ^ j) B⌋₊).filter Nat.Prime)
        ((Ioc 1 ⌊2 * Y⌋₊).filter (fun u => boxIndex u = l ∧ u % k = β)) χ cf)
      (E₁ := Real.log x ^ (-(2 * As)) * Real.log x ^ (2 * CU + 5) +
          (2 / vlo) ^ 2 * 4 * (4 * κ' * Real.log x ^ (-A')) ^ 2 *
            (9 * (1 + |κ'|) * Real.log x ^ (2 * CU + 4)))
      (E₂ := (2 / vlo) ^ 2 * Real.log x ^ (2 * CU + 5))
      hai ha₁ hat (continuous_boxPoly hsmpos hspNpos hUmpos χ cf)
      (fun τ => norm_boxPoly_le hY0 hP0 (lt_of_lt_of_le hvlo hV) hsmpos
        hspNpos hUmpos χ cf τ) hY0 (fun t => ?_) h₁₂ ?_ ?_
      (fun ξ hξ => hB2 _ _ _ _ _ _ _ _ _ k χ cf hd A' E κ' hAP1 hAP2 _ _ (by linarith)
        fun τ hτ => ?_)
      (fun ξ => integral_boxPoly_le hvlo hCm hd hf.box χ (by linarith) (by linarith))
    · exact boxTerm_eq_integral hai harep hY0 s _ _ cf σ i j l α β χ (spareBox_eq hB0 j) hsmpos
        hspNpos hUmpos t
    · positivity
    · positivity
    · have ht : τ - (σ + 2 * Real.pi * ξ) ∈ Set.Icc t₁ t₂ :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have := hrange _ ht ξ hξ
      rwa [sub_add_cancel] at this
  ·
    push Not at hrel
    have h0 : ∀ t, boxTerm Y V s ((Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p) cf ψ₁ σ
        (((i, j), l), ((α, β), χ)) t = 0 := by
      intro t
      rw [boxTerm]
      simp only
      refine mul_eq_zero_of_right _ (sum_eq_zero fun ps hps => sum_eq_zero fun pl hpl =>
        sum_eq_zero fun u hu => ?_)
      rw [hrel ps hps pl hpl u hu, zero_mul, mul_zero]
    simp only [h0, norm_zero]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => by simp,
      intervalIntegral.integral_zero]
    have : 0 ≤ KA * Real.log x ^ (-At) := le_trans (setIntegral_nonneg
      (measurableSet_lt measurable_const continuous_abs.measurable) fun ξ _ => norm_nonneg _) hat
    positivity
theorem shifted_range {L Cm Cf E B' T₀ t σ ξ: ℝ} (hL: 28 ≤ L) (hCf: 0 < Cf)
    (hB₁ : max Cm Cf + 2 ≤ B') (hB₂ : E + (max Cm Cf + 2) ≤ B')
    (ht₁ : L ^ B' ≤ |t|) (ht₂ : |t| ≤ T₀)
    (hσ : |σ| ≤ L ^ Cm) (hξ : |ξ| ≤ L ^ Cf) :
    L ^ E ≤ |t + (σ + 2 * Real.pi * ξ)| ∧ |t + (σ + 2 * Real.pi * ξ)| + 2 ≤ 2 * T₀ := by
  set Mx := max Cm Cf
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hCmM : L ^ Cm ≤ L ^ Mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCfM : L ^ Cf ≤ L ^ Mx := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hM1 : 1 ≤ L ^ Mx := Real.one_le_rpow hL1 (le_trans hCf.le (le_max_right _ _))
  have hpi : |2 * Real.pi * ξ| ≤ 7 * L ^ Mx := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := Real.pi_lt_d2
    have : 0 ≤ |ξ| := abs_nonneg ξ
    nlinarith
  have hs : |σ + 2 * Real.pi * ξ| ≤ 8 * L ^ Mx :=
    (abs_add_le _ _).trans (by linarith)
  have hL2 : (784 : ℝ) ≤ L ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hB'M : 784 * L ^ Mx ≤ L ^ B' := by
    calc 784 * L ^ Mx ≤ L ^ (2 : ℝ) * L ^ Mx := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L ^ (Mx + 2) := by rw [Real.rpow_add hL0]; ring
      _ ≤ L ^ B' := Real.rpow_le_rpow_of_exponent_le hL1 hB₁
  have hB'E : 784 * L ^ E ≤ L ^ B' := by
    calc 784 * L ^ E ≤ L ^ (2 : ℝ) * L ^ E := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ ≤ L ^ Mx * (L ^ (2 : ℝ) * L ^ E) := le_mul_of_one_le_left (by positivity) hM1
      _ = L ^ (E + (Mx + 2)) := by rw [Real.rpow_add hL0, Real.rpow_add hL0]; ring
      _ ≤ L ^ B' := Real.rpow_le_rpow_of_exponent_le hL1 hB₂
  constructor
  · have h : |t| ≤ |t + (σ + 2 * Real.pi * ξ)| + |σ + 2 * Real.pi * ξ| := by
      have := abs_add_le (t + (σ + 2 * Real.pi * ξ)) (-(σ + 2 * Real.pi * ξ))
      rwa [add_neg_cancel_right, abs_neg] at this
    linarith
  · have h := abs_add_le t (σ + 2 * Real.pi * ξ)
    linarith
theorem rpow_mul_five {L: ℝ} (hL: 0 < L) (a b c d e: ℝ) :
    L ^ a * L ^ b * L ^ c * L ^ d * L ^ e = L ^ (a + b + c + d + e) := by
  rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_add hL]
theorem tupleBound_le {L Cm K CU As A' At A₀ KA κ' vlo n: ℝ} (hL: 1 ≤ L) (hvlo: 0 < vlo)
    (hKA : 0 ≤ KA) (hn0 : 0 ≤ n) (hn : n ≤ 64 * L ^ (3 * Cm + 3))
    (hAs : A₀ + (6 * Cm + 6 + 2 * K + 2 * CU + 5) ≤ 2 * As)
    (hA' : 2 * A' = A₀ + (6 * Cm + 6 + 2 * K + 2 * CU + 4))
    (hAt : A₀ + (6 * Cm + 6 + K + 2 * CU + 5) ≤ At) :
    n * (n * (L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
        (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
          L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))))) ≤
      4096 * (1 + (2 / vlo) ^ 2 * 4 * 16 * κ' ^ 2 * (9 * (1 + |κ'|)) + (2 / vlo) ^ 2 * KA) *
        L ^ (-A₀) := by
  have hL0 : 0 < L := by linarith
  set Q := L ^ (6 * Cm + 6) with hQ
  have hQ0 : 0 < Q := by positivity
  have hn2 : n * n ≤ 4096 * Q := by
    have h := mul_le_mul hn hn hn0 (by positivity)
    have : L ^ (3 * Cm + 3) * L ^ (3 * Cm + 3) = Q := by
      rw [← Real.rpow_add hL0, hQ]
      ring_nf
    nlinarith
  set Cκ := (2 / vlo) ^ 2 * 4 * 16 * κ' ^ 2 * (9 * (1 + |κ'|)) with hCκ
  set C₃ := (2 / vlo) ^ 2 * KA with hC₃
  have hCκ0 : 0 ≤ Cκ := by positivity
  have hC₃0 : 0 ≤ C₃ := by positivity
  have h₁ : Q * (L ^ K * L ^ (-(2 * As)) * L ^ (2 * CU + 5) * L ^ K) ≤ L ^ (-A₀) := by
    rw [hQ, ← mul_assoc, ← mul_assoc, ← mul_assoc, rpow_mul_five hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h₂ : Q * (L ^ K * L ^ (-(2 * A')) * L ^ (2 * CU + 4) * L ^ K) ≤ L ^ (-A₀) := by
    rw [hQ, ← mul_assoc, ← mul_assoc, ← mul_assoc, rpow_mul_five hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h₃ : Q * (L ^ K * L ^ (2 * CU + 5) * L ^ (-At) * 1) ≤ L ^ (-A₀) := by
    rw [mul_one, hQ, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
      ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hsq : (4 * κ' * L ^ (-A')) ^ 2 = 16 * κ' ^ 2 * L ^ (-(2 * A')) := by
    rw [mul_pow, mul_pow, rpow_neg_sq hL0.le]
    norm_num
  have hB : L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) =
      L ^ K * L ^ (-(2 * As)) * L ^ (2 * CU + 5) * L ^ K +
        Cκ * (L ^ K * L ^ (-(2 * A')) * L ^ (2 * CU + 4) * L ^ K) +
        C₃ * (L ^ K * L ^ (2 * CU + 5) * L ^ (-At) * 1) := by
    rw [hsq, hCκ, hC₃]
    ring
  have hBQ : Q * (L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At)))) ≤
      (1 + Cκ + C₃) * L ^ (-A₀) := by
    rw [hB, mul_add, mul_add, mul_left_comm Q Cκ, mul_left_comm Q C₃]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hCκ0, mul_le_mul_of_nonneg_left h₃ hC₃0]
  have hB0 : 0 ≤ L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) := by positivity
  generalize L ^ K * ((L ^ (-(2 * As)) * L ^ (2 * CU + 5) +
      (2 / vlo) ^ 2 * 4 * (4 * κ' * L ^ (-A')) ^ 2 * (9 * (1 + |κ'|) * L ^ (2 * CU + 4))) *
        L ^ K + (2 / vlo) ^ 2 * L ^ (2 * CU + 5) * (KA * L ^ (-At))) = Bnd at hBQ hB0 ⊢
  calc n * (n * Bnd) = (n * n) * Bnd := by ring
    _ ≤ (4096 * Q) * Bnd := mul_le_mul_of_nonneg_right hn2 hB0
    _ = 4096 * (Q * Bnd) := by ring
    _ ≤ 4096 * ((1 + Cκ + C₃) * L ^ (-A₀)) := by linarith
    _ = 4096 * (1 + Cκ + C₃) * L ^ (-A₀) := by ring
theorem boxCount_facts {x: ℝ} (hx0: 0 < x) (hL: 1 ≤ Real.log x) :
    1 ≤ ⌈3 * Real.log x⌉₊ ∧ (⌈3 * Real.log x⌉₊ : ℝ) ≤ 4 * Real.log x ∧
      x ^ 2 ≤ (2 : ℝ) ^ ⌈3 * Real.log x⌉₊ := by
  set L := Real.log x
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', ?_, ?_⟩
  · linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * L by linarith)]
  · rw [← Real.rpow_natCast (2 : ℝ) ⌈3 * L⌉₊]
    calc x ^ 2 = Real.exp (2 * L) := by
          rw [show 2 * L = L + L by ring, Real.exp_add, Real.exp_log hx0]
          ring
      _ ≤ Real.exp (Real.log 2 * (3 * L)) := by
          have := Real.log_two_gt_d9
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = (2 : ℝ) ^ (3 * L) := (Real.rpow_def_of_pos two_pos _).symm
      _ ≤ (2 : ℝ) ^ ((⌈3 * L⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset MeasureTheory
theorem exists_integral_tupleSum_high_le (vlo c Cm CU A₀: ℝ) (hvlo: 0 < vlo) (hc: 0 < c)
    (M₁ : ℕ → ℝ) :
    ∃ A' Bmin : ℝ, ∀ E κ' B' : ℝ, Bmin ≤ B' → E + Bmin ≤ B' → ∃ CT : ℝ, 0 ≤ CT ∧
      ∀ᶠ x : ℝ in atTop,
        PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
        ∀ (s : Finset ℕ) (V A B : ℝ) (cf : ℕ → ℂ) (ψ₁ : ℝ → ℂ) (Y σ : ℝ) (k : ℕ) (h : ℤ),
          (∀ p ∈ s, p.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ p ∧
            (p : ℝ) ≤ Real.exp (Real.log x ^ (0.36 : ℝ))) →
          vlo ≤ V → Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) ≤ A →
          B ≤ x * Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20)) →
          (∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ x ^ 2 → ‖cf u‖ ≤ Real.log x ^ CU) →
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ → (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
            (∀ t ∈ Set.Icc t₁ t₂, Real.log x ^ B' ≤ |t| ∧ |t| ≤ x * Real.log x ^ (Cm + 2)) →
            ∫ t in t₁..t₂, ‖twistedPoly Y (fun w => ψ₁ (w / Y) *
                (w : ℂ) ^ ((σ : ℂ) * Complex.I) * ((V⁻¹ : ℝ) : ℂ) *
                ∑ ps ∈ s.filter (· ∣ w), ∑ pl ∈ ((Iic ⌊B⌋₊).filter fun p : ℕ =>
                  p.Prime ∧ A < p).filter (· ∣ w / ps), cf (w / ps / pl)) h k t‖ ^ 2 ≤
              CT * Real.log x ^ (-A₀) := by
  obtain ⟨Cf, K, hCf, hK, hmel⟩ := exists_mellin_piece M₁
  by_cases hCm : 0 ≤ Cm
  swap
  ·
    refine ⟨0, 0, fun E κ' B' _ _ => ⟨0, le_rfl, ?_⟩⟩
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hL
    intro _ _ s V A B cf ψ₁ Y σ k h _ _ _ _ _ _ _ _ _ _ _ hk₁ hk₂
    have : Real.log x ^ Cm < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (lt_of_not_ge hCm)
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
    linarith
  set D := 6 * Cm + 6 + 2 * K + 2 * CU + 5 with hD
  set As := max ((A₀ + D) / 2) 1 with hAs
  have hAs0 : 0 < As := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(A₀ + D - 1) / 2, max Cm Cf + 2, fun E κ' B' hB₁ hB₂ => ?_⟩
  set At := max (A₀ + (6 * Cm + 6 + K + 2 * CU + 5)) 1 with hAt
  obtain ⟨KA, hKA, hmelx⟩ := hmel At (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨4096 * (1 + (2 / vlo) ^ 2 * 4 * 16 * κ' ^ 2 * (9 * (1 + |κ'|)) + (2 / vlo) ^ 2 * KA),
    by positivity, ?_⟩
  filter_upwards [hmelx, eventually_tupleFacts hc Cm,
    eventually_boxTwistBound Cm CU vlo As hvlo hCm hAs0] with x hmelx hf hB2
  intro hAP1 hAP2 s V A B cf ψ₁ Y σ k h hs hV hA hB hcf hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ t₁ t₂
    h₁₂ hrange
  obtain ⟨a, hai, ha₁, harep, hat⟩ := hmelx ψ₁ hψ hψs hψd
  set L := Real.log x with hLdef
  have hL : 28 ≤ L := hf.big
  have hL1 : 1 ≤ L := by linarith
  have hx0 : 0 < x := by linarith [hf.box.2.1]
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  set e := Real.exp (c * L / Real.log L ^ 20) with he
  have hxe : x / e ≤ x := div_le_self hx0.le (Real.one_le_exp (by positivity))
  have hBx : B ≤ x / e := by
    rw [div_eq_mul_inv, he, ← Real.exp_neg]
    exact hB
  set sp := (Iic ⌊B⌋₊).filter fun p : ℕ => p.Prime ∧ A < p with hsp
  have hspP : ∀ p ∈ sp, p.Prime ∧ A < p ∧ (p : ℝ) ≤ B := by
    intro p hp
    obtain ⟨hp₁, hp₂, hp₃⟩ := mem_filter.1 hp
    have hB0 : 0 ≤ B := by
      by_contra hneg
      push Not at hneg
      have h := mem_Iic.1 hp₁
      rw [Nat.floor_of_nonpos hneg.le] at h
      have := hp₂.two_le
      omega
    exact ⟨hp₂, hp₃, (Nat.le_floor_iff hB0).1 (mem_Iic.1 hp₁)⟩
  obtain ⟨hN₀1, hN₀L, hN₀x⟩ := boxCount_facts hx0 hL1
  set N₀ := ⌈3 * L⌉₊ with hN₀
  have hYx : 2 * Y ≤ x ^ 2 := by
    have h := hf.box.2.2.2.1
    have : x * Real.exp (L ^ (0.47 : ℝ)) ≤ x * (x / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    nlinarith
  have hbox : ∀ p : ℕ, (p : ℝ) ≤ x ^ 2 → boxIndex p < N₀ := fun p hp =>
    boxIndex_lt hN₀1 (by exact_mod_cast hp.trans hN₀x)
  have h36x : Real.exp (L ^ (0.36 : ℝ)) ≤ x / 2 := by
    have h₁ := hf.m36
    have h₂ := hf.m47
    have h₃ : Real.exp (L ^ (0.36 : ℝ)) ≤ Real.exp (L ^ (0.47 : ℝ)) :=
      Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have h₄ := hf.box.2.2.2.1
    linarith [Real.exp_pos (L ^ (0.47 : ℝ))]
  have hx2 : x ≤ x ^ 2 := by nlinarith [hf.box.2.1]
  have hdecomp := twistedPoly_eq_sum_boxTerm (V := V) hY0 s sp
    (fun p hp => (hs p hp).1.pos) (fun p hp => (hspP p hp).1.pos)
    (fun ps hps pl hpl => by
      have h₁ := (hs ps hps).2.2
      have h₂ := (hspP pl hpl).2.2
      have he1 : 2 * Real.exp (L ^ (0.36 : ℝ)) ≤ e := hf.m36
      push_cast
      calc (ps : ℝ) * pl ≤ Real.exp (L ^ (0.36 : ℝ)) * (x / e) :=
            mul_le_mul h₁ (h₂.trans hBx) (Nat.cast_nonneg _) (by positivity)
        _ < x := by
            rw [mul_div_assoc', div_lt_iff₀ (Real.exp_pos _)]
            nlinarith [Real.exp_pos (L ^ (0.36 : ℝ))]
        _ ≤ Y := le_trans (le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity)))
            hY₁)
    ψ₁ hψs cf σ hk₁ h
    (fun p hp => hbox p (by linarith [(hs p hp).2.2]))
    (fun p hp => hbox p (by linarith [(hspP p hp).2.2]))
    (fun u hu => hbox u (by
      have := (mem_Ioc.1 hu).2
      have : (u : ℝ) ≤ 2 * Y := (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
      linarith))
    (fun p hp => by
      have hpP := (hspP p hp).1
      refine (Nat.Prime.coprime_iff_not_dvd hpP).2 fun hdvd => ?_
      have hpk := Nat.le_of_dvd (by omega) hdvd
      have : (p : ℝ) ≤ k := by exact_mod_cast hpk
      have : 2 * L ^ Cm ≤ e := hf.mCm
      have : 0 < L ^ Cm := by positivity
      linarith [(hspP p hp).2.1])
  simp_rw [hdecomp]
  have : NeZero k := ⟨by omega⟩
  have hlen : t₂ - t₁ ≤ 4 * (x * L ^ (Cm + 2)) := by
    have h₁ := (hrange t₁ ⟨le_rfl, h₁₂⟩).2
    have h₂ := (hrange t₂ ⟨h₁₂, le_rfl⟩).2
    have := le_abs_self t₂
    have := neg_abs_le t₁
    have : 0 ≤ x * L ^ (Cm + 2) := by positivity
    linarith
  have hrange' : ∀ t ∈ Set.Icc t₁ t₂, ∀ ξ : ℝ, |ξ| ≤ L ^ Cf →
      L ^ E ≤ |t + (σ + 2 * Real.pi * ξ)| ∧
        |t + (σ + 2 * Real.pi * ξ)| + 2 ≤ 2 * (x * L ^ (Cm + 2)) :=
    fun t ht ξ hξ => shifted_range hL hCf hB₁ hB₂ (hrange t ht).1 (hrange t ht).2 hσ hξ
  refine (integral_norm_sum_sq_le (boxSet N₀ k) _
    (fun m _ => Erdos821.P5Marked.norm_cchi_le k h m.2.2 _) _
    (fun m _ => continuous_boxTerm (fun p hp => (hs p hp).1.pos)
      (fun p hp => (hspP p hp).1.pos) cf ψ₁ σ m) h₁₂).trans ?_
  have hterm := fun m (_ : m ∈ boxSet N₀ k) => integral_boxTerm_le hc hvlo hCm hf hB2 hAP1
    hAP2 hai ha₁ harep hat hs hV hA hB hcf hψs hY₁ hY₂ hk₁ hk₂ h₁₂ hlen hrange' m
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (Nat.cast_nonneg _)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (#(boxSet N₀ k) : ℝ) ≤ 64 * L ^ (3 * Cm + 3) := by
    have h₁ : (#(boxSet N₀ k) : ℝ) ≤ (N₀ : ℝ) ^ 3 * (k : ℝ) ^ 3 := by
      exact_mod_cast card_boxSet_le N₀ k
    have h₂ : (k : ℝ) ^ 3 ≤ L ^ (3 * Cm) := by
      calc (k : ℝ) ^ 3 ≤ (L ^ Cm) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk₂ 3
        _ = L ^ (3 * Cm) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            ring_nf
    have h₃ : (N₀ : ℝ) ^ 3 ≤ (4 * L) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN₀L 3
    have h₄ : (4 * L) ^ 3 * L ^ (3 * Cm) = 64 * L ^ (3 * Cm + 3) := by
      rw [Real.rpow_add (by linarith), mul_pow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    calc (#(boxSet N₀ k) : ℝ) ≤ (N₀ : ℝ) ^ 3 * (k : ℝ) ^ 3 := h₁
      _ ≤ (4 * L) ^ 3 * L ^ (3 * Cm) := mul_le_mul h₃ h₂ (by positivity) (by positivity)
      _ = 64 * L ^ (3 * Cm + 3) := h₄
  exact tupleBound_le hL1 hvlo hKA.le (Nat.cast_nonneg _) hcard
    (by rw [hAs]; linarith [le_max_left ((A₀ + D) / 2) 1]) (by rw [hD]; ring)
    (le_max_left _ _)
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided
open Filter
theorem exists_integral_tuple_high_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (m₀ : ℕ)
    (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) :
    ∃ A' Bmin : ℝ, ∀ E κ' B' : ℝ, Bmin ≤ B' → E + Bmin ≤ B' → ∃ CT : ℝ,
      ∀ᶠ x : ℝ in atTop,
        PrimeTwistBound x A' E Cm κ' → IntegerKernelBound x Cm κ' →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
          GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ gs ∉ big,
          ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
            InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
            (∀ Q, |Bc Q| ≤ 1) →
          ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
            (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
            (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
          ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
            (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
            (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
          ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
            x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
            Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
            |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
            (∫ t in (Real.log x ^ B')..(x * Real.log x ^ (Cm + 2)),
                ‖twistedPoly Y (tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
              CT * Real.log x ^ (-A₀)) ∧
            ∫ t in -(x * Real.log x ^ (Cm + 2))..-(Real.log x ^ B'),
                ‖twistedPoly Y (tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
              CT * Real.log x ^ (-A₀) := by
  obtain ⟨CW, hCW⟩ := exists_norm_markedListWeight_le_rpow q₀ c₀ C₀ vlo vhi hq₀ hq₀₁ hvlo m₀
  obtain ⟨A', Bmin, hgen⟩ := TupleHigh.exists_integral_tupleSum_high_le vlo c Cm
    (1 + ((d : ℝ) + 1) + CW) A₀ hvlo hc M₁
  refine ⟨A', Bmin, fun E κ' B' hB₁ hB₂ => ?_⟩
  obtain ⟨CT, hCT0, hx⟩ := hgen E κ' B' hB₁ hB₂
  refine ⟨CT, ?_⟩
  filter_upwards [hx, hCW, eventually_markedWeight_band_le q alo ahi K₀ CN hq hq₁ halo,
    Real.tendsto_log_atTop.eventually_ge_atTop (4 ^ d + 1), eventually_ge_atTop (1 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0]
    with x hx hCW h𝒲 hL hx1 hT
  intro hAP1 hAP2 ι _ _ P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ
    hψs hψd Y σ k h hY₁ hY₂ hσ hk₁ hk₂
  simp only [Function.comp_apply] at hT
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := le_trans (by linarith [pow_pos (by norm_num : (0 : ℝ) < 4) d]) hL
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  have hT₀0 : 0 ≤ x * L ^ (Cm + 2) := by positivity
  set cf : ℕ → ℂ := fun n => ((markedWeight Finset.univ q (fun i => band x (a i)) n *
      weightedSlotCount x u v Bc n : ℝ) : ℂ) *
    markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b n with hcf
  have htup : tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ = fun w : ℕ => ψ₁ (w / Y) *
      (w : ℂ) ^ ((σ : ℂ) * Complex.I) * (((harmonicMass (P gs))⁻¹ : ℝ) : ℂ) *
      ∑ ps ∈ (P gs).filter (· ∣ w), ∑ pl ∈ ((Finset.Iic ⌊x ^ v (Fin.last d)⌋₊).filter
        fun p : ℕ => p.Prime ∧ x ^ u (Fin.last d) < p).filter (· ∣ w / ps), cf (w / ps / pl) :=
    rfl
  have hboth : ∀ t₁ t₂ : ℝ, (∀ t ∈ Set.Icc t₁ t₂, L ^ B' ≤ |t| ∧ |t| ≤ x * L ^ (Cm + 2)) →
      ∫ t in t₁..t₂, ‖twistedPoly Y (tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 ≤
        CT * L ^ (-A₀) := by
    intro t₁ t₂ hrange
    rcases le_or_gt t₁ t₂ with h₁₂ | h₁₂
    swap
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h₁₂.le]
      have : 0 ≤ ∫ t in Set.Ioc t₂ t₁,
          ‖twistedPoly Y (tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t‖ ^ 2 :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
      have : 0 ≤ CT * L ^ (-A₀) := by positivity
      linarith
    by_cases hslot : ∃ i : Fin d, v i.castSucc ≤ u i.castSucc
    · obtain ⟨i, hi⟩ := hslot
      have h𝒜 : ∀ n, weightedSlotCount x u v Bc n = 0 := by
        intro n
        rw [weightedSlotCount]
        refine Finset.sum_eq_zero fun Q hQ => absurd hQ ?_
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        rintro ⟨hQ, -⟩
        obtain ⟨hQ₁, -, hQ₂⟩ := Finset.mem_filter.1 (hQ i)
        have h₁ : (Q i : ℝ) ≤ x ^ v i.castSucc := by
          have hle := Finset.mem_Iic.1 hQ₁
          exact (Nat.cast_le.2 hle).trans (Nat.floor_le (by positivity))
        have h₂ : x ^ v i.castSucc ≤ x ^ u i.castSucc := Real.rpow_le_rpow_of_exponent_le hx1 hi
        linarith
      have h0 : ∀ t, twistedPoly Y (tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ) h k t = 0 := by
        intro t
        rw [twistedPoly]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => ?_)
        rw [tupleCoeff]
        simp only [h𝒜, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
      simp only [h0, norm_zero]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t _ => by simp,
        intervalIntegral.integral_zero]
      positivity
    push Not at hslot
    set ε := c / Real.log L ^ 20 with hε
    have hε0 : 0 < ε := by positivity
    have hu : ε ≤ u (Fin.last d) := hsl.1 _
    have hv : v (Fin.last d) ≤ 1 - ε := by
      have h := hsl.2
      change ∑ i, v i ≤ 1 - c / Real.log L ^ 20 at h
      rw [Fin.sum_univ_castSucc] at h
      have : 0 ≤ ∑ i : Fin d, v i.castSucc := Finset.sum_nonneg fun i _ =>
        (hε0.le.trans (hsl.1 _)).trans (hslot i).le
      change v (Fin.last d) ≤ 1 - c / Real.log L ^ 20
      linarith
    have hA : Real.exp (c * L / Real.log L ^ 20) ≤ x ^ u (Fin.last d) := by
      rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, ← hLdef]
      calc c * L / Real.log L ^ 20 = L * ε := by rw [hε]; ring
        _ ≤ L * u (Fin.last d) := mul_le_mul_of_nonneg_left hu hL0.le
    have hB : x ^ v (Fin.last d) ≤ x * Real.exp (-(c * L / Real.log L ^ 20)) := by
      rw [Real.rpow_def_of_pos hx0, ← hLdef]
      calc Real.exp (L * v (Fin.last d)) ≤ Real.exp (L * (1 - ε)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv hL0.le)
        _ = x * Real.exp (-(c * L / Real.log L ^ 20)) := by
            have hexpL : Real.exp L = x := Real.exp_log hx0
            rw [mul_sub, mul_one, sub_eq_add_neg, Real.exp_add, hexpL, hε]
            ring_nf
    have hs : ∀ p ∈ P gs, p.Prime ∧ Real.exp (L ^ (0.27 : ℝ)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (L ^ (0.36 : ℝ)) := by
      intro p hp
      have hp' := hadm.2.2.2.2.2.2.1 gs hgs hp
      rw [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp'
      exact ⟨hp'.2, Nat.ceil_le.1 hp'.1.1, (Nat.le_floor_iff (by positivity)).1 hp'.1.2⟩
    have hcfb : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ 2 → ‖cf n‖ ≤ L ^ (1 + ((d : ℝ) + 1) + CW) := by
      intro n hn1 hnx
      obtain ⟨h𝒲0, h𝒲1⟩ := h𝒲 r a hin n
      have h𝒜 : |weightedSlotCount x u v Bc n| ≤ L ^ ((d : ℝ) + 1) := by
        rw [weightedSlotCount]
        refine (TupleHigh.abs_sum_filter_prod_dvd_le _ (fun i p hp =>
          (Finset.mem_filter.1 hp).2.1) Bc hBc hn1).trans ?_
        have hω := TupleHigh.card_primeFactors_le hn1
        have hlog : Real.log n ≤ 2 * L := by
          rw [show 2 * L = Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring]
          exact Real.log_le_log (by exact_mod_cast hn1) hnx
        calc (n.primeFactors.card : ℝ) ^ d ≤ (4 * L) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) d
          _ = 4 ^ d * L ^ d := mul_pow _ _ _
          _ ≤ L * L ^ d := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = L ^ ((d : ℝ) + 1) := by
              rw [Real.rpow_add hL0, Real.rpow_natCast, Real.rpow_one]
              ring
      have hW := hCW P big hadm (J + 1) (Function.update (unsharedSlots C) gs ∅) b
        (fun g => by
          rcases eq_or_ne g gs with rfl | hg
          · rw [Function.update_self, Finset.card_empty]
            omega
          · rw [Function.update_of_ne hg]
            refine (Finset.card_insert_le _ _).trans ?_
            rw [Finset.card_map]
            exact Nat.add_le_add_right (hC g) 1) hb n
      rw [hcf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg h𝒲0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      exact mul_le_mul (mul_le_mul h𝒲1 h𝒜 (abs_nonneg _) hL0.le) hW (norm_nonneg _)
        (by positivity)
    rw [htup]
    exact hx hAP1 hAP2 (P gs) (harmonicMass (P gs)) (x ^ u (Fin.last d)) (x ^ v (Fin.last d))
      cf ψ₁ Y σ k h hs (hadm.2.2.2.2.2.1 gs).1 hA hB hcfb hψ hψs hψd hY₁ hY₂ hσ hk₁ hk₂ t₁ t₂
      h₁₂ hrange
  constructor
  · refine hboth _ _ fun t ht => ?_
    have h₁ : 0 < L ^ B' := by positivity
    rw [abs_of_pos (lt_of_lt_of_le h₁ ht.1)]
    exact ⟨ht.1, ht.2⟩
  · refine hboth _ _ fun t ht => ?_
    have h₁ : 0 < L ^ B' := by positivity
    rw [abs_of_neg (lt_of_le_of_lt ht.2 (neg_lt_zero.2 h₁))]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
end Erdos408.TwoSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
