import Mathlib
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.ReciprocalChordSum
import Conjectures.Goldbach.TypeIiSpacingBound

/- Vaughan.Coeff -/
section

open NumberField CMGold

noncomputable section
namespace CubicVaughan

variable {K : Type} [Field K] [NumberField K]

def low (U : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ U then f n else 0

def high (U : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  if U < n then f n else 0

def smallCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (U : ℕ) : ℕ → ℂ :=
  LSeries.convolution (low U (qMuCoeff ξ)) (low U (qPrimeCoeff ξ))

def longCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (U : ℕ) : ℕ → ℂ :=
  LSeries.convolution (low U (qMuCoeff ξ)) (qDirCoeff ξ)

end CubicVaughan
end

end

/- Vaughan.Vaughan -/
section

open NumberField CMGold Finset

noncomputable section
namespace CubicVaughan

variable {K : Type} [Field K] [NumberField K]

private theorem low_add_high (U : ℕ) (f : ℕ → ℂ) : low U f + high U f = f := by
  funext n
  by_cases hn : n ≤ U
  · simp only [Pi.add_apply, low, high, ite_eq_left hn, ite_eq_right (not_lt_of_ge hn), add_zero]
  · simp only [Pi.add_apply, low, high, ite_eq_right hn, ite_eq_left (lt_of_not_ge hn), zero_add]

private theorem conv_rotate (f g h : ℕ → ℂ) :
    LSeries.convolution f (LSeries.convolution g h) =
      LSeries.convolution g (LSeries.convolution f h) := by
  simp only [LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self,
    mul_left_comm (toArithmeticFunction f) (toArithmeticFunction g)]

private theorem conv_assoc (f g h : ℕ → ℂ) :
    LSeries.convolution (LSeries.convolution f g) h =
      LSeries.convolution f (LSeries.convolution g h) := by
  simp only [LSeries.convolution, ArithmeticFunction.toArithmeticFunction_eq_self, mul_assoc]

private theorem conv_add_right (f g h : ℕ → ℂ) :
    LSeries.convolution f (g + h) =
      LSeries.convolution f g + LSeries.convolution f h := by
  funext n
  simp only [LSeries.convolution_def, Pi.add_apply, mul_add, sum_add_distrib]

private theorem conv_add_left (f g h : ℕ → ℂ) :
    LSeries.convolution (f + g) h =
      LSeries.convolution f h + LSeries.convolution g h := by
  funext n
  simp only [LSeries.convolution_def, Pi.add_apply, add_mul, sum_add_distrib]

private theorem conv_delta (f : ℕ → ℂ) (hf : f 0 = 0) :
    LSeries.convolution f LSeries.delta = f := by
  have hd : toArithmeticFunction LSeries.delta = 1 := by
    apply ArithmeticFunction.ext
    intro n
    by_cases h : n = 0 <;> simp [toArithmeticFunction, ArithmeticFunction.one_apply, LSeries.delta, h]
  rw [LSeries.convolution, hd, mul_one]
  funext n
  by_cases h : n = 0 <;> simp [toArithmeticFunction, h, hf]

theorem smallCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) {U n : ℕ} (hn : U ^ 2 < n) :
    smallCoeff ξ U n = 0 := by
  rw [smallCoeff, LSeries.convolution_def]
  refine sum_eq_zero fun d hd => ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases h₁ : d.1 ≤ U
  · have h₂ : ¬ d.2 ≤ U := by
      intro h₂
      exact hn.not_ge (by rw [← hmul, sq]; exact Nat.mul_le_mul h₁ h₂)
    rw [low, low, ite_eq_right h₂, mul_zero]
  · rw [low, ite_eq_right h₁, zero_mul]

theorem low_longCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) {U : ℕ} (hU : 1 ≤ U) :
    low U (longCoeff ξ U) = LSeries.delta := by
  funext n
  by_cases hn : n ≤ U
  · rw [low, ite_eq_left hn, longCoeff, ← qMuCoeff_conv_qDirCoeff ξ, LSeries.convolution_def,
      LSeries.convolution_def]
    refine sum_congr rfl fun d hd => ?_
    have h₂ := (Nat.ne_zero_of_mem_divisorsAntidiagonal hd).2
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hd).1
    have h₁ : d.1 ≤ U :=
      (Nat.le_mul_of_pos_right d.1 (Nat.pos_of_ne_zero h₂)).trans (hmul.le.trans hn)
    rw [low, ite_eq_left h₁]
  · rw [low, ite_eq_right hn, LSeries.delta, ite_eq_right (show n ≠ 1 by omega)]

theorem prime_identity (ξ : Ideal (𝓞 K) →*₀ ℂ) {U : ℕ} (hU : 1 ≤ U) (n : ℕ) :
    qPrimeCoeff ξ n = low U (qPrimeCoeff ξ) n +
      LSeries.convolution (low U (qMuCoeff ξ)) (LSeries.logMul (qDirCoeff ξ)) n -
      LSeries.convolution (smallCoeff ξ U) (qDirCoeff ξ) n -
      LSeries.convolution (high U (qPrimeCoeff ξ)) (high U (longCoeff ξ U)) n := by
  have h₁ : LSeries.convolution (low U (qMuCoeff ξ)) (LSeries.logMul (qDirCoeff ξ)) =
      LSeries.convolution (qPrimeCoeff ξ) (longCoeff ξ U) := by
    rw [← qPrimeCoeff_conv_qDirCoeff ξ, longCoeff, conv_rotate]
  have h₂ : LSeries.convolution (smallCoeff ξ U) (qDirCoeff ξ) =
      LSeries.convolution (low U (qPrimeCoeff ξ)) (longCoeff ξ U) := by
    rw [smallCoeff, conv_assoc, conv_rotate, longCoeff]
  have h₃ : LSeries.convolution (qPrimeCoeff ξ) (longCoeff ξ U) =
      LSeries.convolution (low U (qPrimeCoeff ξ)) (longCoeff ξ U) +
      LSeries.convolution (high U (qPrimeCoeff ξ)) (longCoeff ξ U) := by
    rw [← conv_add_left, low_add_high]
  have h₄ : LSeries.convolution (high U (qPrimeCoeff ξ)) (longCoeff ξ U) =
      high U (qPrimeCoeff ξ) +
      LSeries.convolution (high U (qPrimeCoeff ξ)) (high U (longCoeff ξ U)) := by
    conv_lhs => arg 2; rw [← low_add_high U (longCoeff ξ U)]
    rw [conv_add_right, low_longCoeff ξ hU, conv_delta _ (by simp [high])]
  have h := congrFun (low_add_high U (qPrimeCoeff ξ)) n
  rw [Pi.add_apply] at h
  rw [h₁, h₂, h₃, h₄, Pi.add_apply, Pi.add_apply]
  calc
    _ = low U (qPrimeCoeff ξ) n + high U (qPrimeCoeff ξ) n := h.symm
    _ = _ := by ring

private theorem weighted_hyperbola (X : ℕ) (f g w : ℕ → ℂ) :
    ∑ k ∈ Icc 1 X, LSeries.convolution f g k * w k =
      ∑ m ∈ Icc 1 X, ∑ n ∈ Icc 1 (X / m), f m * g n * w (m * n) := by
  simp_rw [LSeries.convolution_def, Finset.sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun t _ => ⟨t.2.1, t.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, m, n⟩ ht
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at ht
    obtain ⟨⟨_, hk⟩, rfl, hmn⟩ := ht
    have hm : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul hmn)
    have hn : 0 < n := Nat.pos_of_ne_zero (right_ne_zero_of_mul hmn)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm, (Nat.le_mul_of_pos_right m hn).trans hk⟩,
      mem_Icc.mpr ⟨hn, (Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hk)⟩⟩
  · rintro ⟨k, m, n⟩ ht ⟨l, r, s⟩ hu he
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at ht hu
    obtain ⟨_,rfl,_⟩ := ht
    obtain ⟨_,rfl,_⟩ := hu
    cases he
    rfl
  · rintro ⟨m, n⟩ ht
    simp only [mem_sigma, mem_Icc] at ht
    obtain ⟨⟨hm, _⟩, hn, hmn⟩ := ht
    have hpos : 0 < m * n := Nat.mul_pos hm hn
    have hle : m * n ≤ X := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm).mp hmn
    exact ⟨⟨m * n, m, n⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, rfl⟩
  · rintro ⟨k, m, n⟩ ht
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at ht
    rw [ht.2.1]

private theorem weighted_short (X Y : ℕ) (f g w : ℕ → ℂ) (hf : ∀ m, Y < m → f m = 0) :
    ∑ k ∈ Icc 1 X, LSeries.convolution f g k * w k =
      ∑ m ∈ Icc 1 Y, f m * ∑ n ∈ Icc 1 (X / m), g n * w (m * n) := by
  rw [weighted_hyperbola]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro m hm hx
    simp only [mem_Icc] at hm hx
    simp [hf m (by omega)]
  · intro m hm hx
    simp only [mem_Icc] at hm hx
    simp [Nat.div_eq_of_lt (show X < m by omega)]
  · intro m _ _
    simp only [mul_sum, mul_assoc]

private theorem weighted_long (X U : ℕ) (f g w : ℕ → ℂ) :
    ∑ k ∈ Icc 1 X, LSeries.convolution (high U f) (high U g) k * w k =
      ∑ m ∈ Ioc U X, ∑ n ∈ Ioc U (X / m), f m * g n * w (m * n) := by
  rw [weighted_hyperbola]
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  · intro m hm hx
    simp only [mem_Icc, mem_Ioc] at hm hx
    simp [high, show ¬ U < m by omega]
  · intro m hm hx
    simp only [mem_Icc, mem_Ioc] at hm hx
    omega
  · intro m _ hm
    have h := (mem_Ioc.mp hm).1
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro n hn hx
      simp only [mem_Icc, mem_Ioc] at hn hx
      simp [high, show ¬ U < n by omega]
    · intro n hn hx
      simp only [mem_Icc, mem_Ioc] at hn hx
      omega
    · intro n _ hn
      simp only [high, ite_eq_left h, ite_eq_left (mem_Ioc.mp hn).1]

theorem weighted_vaughan (ξ : Ideal (𝓞 K) →*₀ ℂ) (X U : ℕ) (w : ℕ → ℂ)
    (hU : 1 ≤ U) (hUX : U ≤ X) :
    (∑ n ∈ Icc 1 X, qPrimeCoeff ξ n * w n) =
      (∑ n ∈ Icc 1 U, qPrimeCoeff ξ n * w n) +
      (∑ m ∈ Icc 1 U, qMuCoeff ξ m *
        ∑ n ∈ Icc 1 (X / m), (Real.log (n : ℝ) : ℂ) * qDirCoeff ξ n * w (m * n)) -
      (∑ m ∈ Icc 1 (U ^ 2), smallCoeff ξ U m *
        ∑ n ∈ Icc 1 (X / m), qDirCoeff ξ n * w (m * n)) -
      (∑ m ∈ Ioc U X, ∑ n ∈ Ioc U (X / m),
        qPrimeCoeff ξ m * longCoeff ξ U n * w (m * n)) := by
  have hshort : (∑ k ∈ Icc 1 X, low U (qPrimeCoeff ξ) k * w k) =
      ∑ k ∈ Icc 1 U, qPrimeCoeff ξ k * w k := by
    refine sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro k hk hk'
      simp only [mem_Icc] at hk hk'
      simp [low, show ¬ k ≤ U by omega]
    · intro k hk hk'
      simp only [mem_Icc] at hk hk'
      omega
    · intro k _ hk
      rw [low, ite_eq_left (mem_Icc.mp hk).2]
  calc
    _ = ∑ n ∈ Icc 1 X, (low U (qPrimeCoeff ξ) n +
        LSeries.convolution (low U (qMuCoeff ξ)) (LSeries.logMul (qDirCoeff ξ)) n -
        LSeries.convolution (smallCoeff ξ U) (qDirCoeff ξ) n -
        LSeries.convolution (high U (qPrimeCoeff ξ)) (high U (longCoeff ξ U)) n) * w n :=
      sum_congr rfl fun n _ => congrArg (· * w n) (prime_identity ξ hU n)
    _ = _ := by
      simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
      rw [hshort,
        weighted_short X U _ _ _ (fun m hm => by rw [low, ite_eq_right hm.not_ge]),
        weighted_short X (U^2) _ _ _ (fun _ hm => smallCoeff_zero ξ hm), weighted_long]
      congr 3
      refine sum_congr rfl fun m hm => ?_
      rw [low, ite_eq_left (mem_Icc.mp hm).2]
      simp only [LSeries.logMul, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem vaughan (ξ : Ideal (𝓞 K) →*₀ ℂ) (X U : ℕ) (a : ℝ) (hU : 1 ≤ U) (hUX : U ≤ X) :
    (∑ n ∈ Icc 1 X, qPrimeCoeff ξ n *
      Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (∑ n ∈ Icc 1 U, qPrimeCoeff ξ n *
        Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)) +
      (∑ m ∈ Icc 1 U, qMuCoeff ξ m * ∑ n ∈ Icc 1 (X / m),
        (Real.log (n : ℝ) : ℂ) * qDirCoeff ξ n *
          Complex.exp (((2 * Real.pi * a * ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) -
      (∑ m ∈ Icc 1 (U ^ 2), smallCoeff ξ U m * ∑ n ∈ Icc 1 (X / m),
        qDirCoeff ξ n *
          Complex.exp (((2 * Real.pi * a * ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) -
      (∑ m ∈ Ioc U X, ∑ n ∈ Ioc U (X / m),
        qPrimeCoeff ξ m * longCoeff ξ U n *
          Complex.exp (((2 * Real.pi * a * ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) :=
  weighted_vaughan ξ X U
    (fun n => Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)) hU hUX

end CubicVaughan
end

end

/- DiskBridge.CoeffBound -/
section

open NumberField CMGold Finset Filter
open scoped Classical

noncomputable section
namespace CubicVaughan

variable (K : Type) [Field K] [NumberField K]

private def normMass (d : ℕ) : ℝ := ∑ I ∈ idealLayer K d, vm I

private lemma mass_nonneg (d : ℕ) : 0 ≤ normMass K d :=
  sum_nonneg fun _ _ => vm_nonneg _

private lemma mass_one : normMass K 1 = 0 := by
  rw [normMass, idealLayer_one, sum_singleton, vm_one]

private lemma mass_convolution (n : ℕ) :
    (qRepCount K n : ℝ) * Real.log (n : ℝ) =
      ∑ d ∈ n.divisors, normMass K d * (qRepCount K (n / d) : ℝ) := by
  have h := sum_idealLayer_divisors (K := K) (fun I _ => vm I) n
  rw [← Nat.sum_divisorsAntidiagonal (fun d e => normMass K d * (qRepCount K e : ℝ))]
  calc
    _ = ∑ _I ∈ idealLayer K n, Real.log (n : ℝ) := by
      rw [sum_const, nsmul_eq_mul, qRepCount]
    _ = ∑ I ∈ idealLayer K n, ∑ J ∈ idealDivisors I, vm J := by
      refine sum_congr rfl fun I hI => ?_
      obtain ⟨hne, he⟩ := mem_idealLayer.mp hI
      rw [sum_idealDivisors_vm hne, he]
    _ = _ := by
      rw [← h]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_product, normMass, sum_mul]
      refine sum_congr rfl fun I _ => ?_
      change (∑ _J ∈ idealLayer K q.2, vm I) = vm I * (qRepCount K q.2 : ℝ)
      rw [sum_const, nsmul_eq_mul, mul_comm, qRepCount]

private lemma mass_sum_bound {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, normMass K d ≤ (deg K : ℝ) * Real.log (n : ℝ) := by
  have hI : spanI (n : 𝓞 K) ≠ 0 :=
    mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr (by omega))
  have hd : (n.divisors : Set ℕ).PairwiseDisjoint (idealLayer K) := by
    intro u _ v _ huv
    refine disjoint_left.mpr fun I hu hv => huv ?_
    exact (mem_idealLayer.mp hu).2.symm.trans (mem_idealLayer.mp hv).2
  have hs : n.divisors.biUnion (idealLayer K) ⊆ idealDivisors (spanI (n : 𝓞 K)) := by
    intro I h
    obtain ⟨d, hd', hId⟩ := mem_biUnion.mp h
    have hi : I ∣ spanI (d : 𝓞 K) := by
      rw [Ideal.dvd_iff_le, ← (mem_idealLayer.mp hId).2]
      exact Ideal.span_singleton_absNorm_le I
    rw [mem_idealDivisors hI]
    obtain ⟨m, hm⟩ := Nat.dvd_of_mem_divisors hd'
    rw [hm, Nat.cast_mul, spanI_mul]
    exact dvd_mul_of_dvd_left hi _
  unfold normMass
  rw [← sum_biUnion hd]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hI, absNorm_spanI, nrm_natCast, Nat.cast_pow, Real.log_pow]

private lemma discounted_mass (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∑ d ∈ n.divisors, normMass K d / (d : ℝ) ^ δ ≤ Real.log (n : ℝ) := by
  let B := 2 * ((deg K : ℝ) + 1)
  have hB : 0 < B := by unfold B; positivity
  have hpow : Tendsto (fun d : ℕ => (d : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hpow.eventually (eventually_ge_atTop B))
  let W := ∑ d ∈ range T, normMass K d
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop (2 * W))] with n hn hW
  have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ ∑ d ∈ n.divisors,
        ((if d < T then normMass K d else 0) + normMass K d / B) := by
      refine sum_le_sum fun d hd => ?_
      have hm := mass_nonneg K d
      by_cases hdT : d < T
      · rw [ite_eq_left hdT]
        apply le_add_of_le_of_nonneg _ (div_nonneg hm hB.le)
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        exact div_le_self hm (Real.one_le_rpow (by exact_mod_cast hd1) hδ.le)
      · rw [ite_eq_right hdT, zero_add]
        exact div_le_div_of_nonneg_left hm hB (hT d (le_of_not_gt hdT))
    _ ≤ W + (deg K : ℝ) * Real.log (n : ℝ) / B := by
      rw [sum_add_distrib, ← sum_filter, ← sum_div]
      refine add_le_add ?_ (div_le_div_of_nonneg_right (mass_sum_bound K hn) hB.le)
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (mem_filter.mp hi).2) (fun i _ _ => mass_nonneg K i)
    _ ≤ W + Real.log (n : ℝ) / 2 := by
      apply add_le_add_right
      rw [div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 2)]
      unfold B
      nlinarith
    _ ≤ _ := by linarith

theorem repCount_subpower (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (qRepCount K n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (discounted_mass K δ hδ))
  let C : ℝ := 1 + ∑ i ∈ range N, (qRepCount K i : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hs : n < N
    · have hnC : (qRepCount K n : ℝ) ≤ C := by
        exact le_add_of_nonneg_of_le zero_le_one
          (single_le_sum (f := fun i => (qRepCount K i : ℝ)) (fun _ _ => by positivity)
            (mem_range.mpr hs))
      exact hnC.trans (le_mul_of_one_le_right hC.le
        (Real.one_le_rpow (by exact_mod_cast hn) hδ.le))
    obtain ⟨hn2, hmass⟩ := hN n (le_of_not_gt hs)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n from hn2))
    apply (mul_le_mul_iff_left₀ hlog).mp
    rw [mass_convolution]
    calc
      _ ≤ C * (n : ℝ) ^ δ * ∑ d ∈ n.divisors, normMass K d / (d : ℝ) ^ δ := by
        rw [mul_sum]
        refine sum_le_sum fun d hd => ?_
        have hd1 := Nat.pos_of_mem_divisors hd
        have hdv := Nat.dvd_of_mem_divisors hd
        by_cases hd' : d = 1
        · rw [hd', mass_one, zero_mul, zero_div, mul_zero]
        have hd2 : 1 < d := by omega
        have he := ih (n / d) (Nat.div_lt_self hn hd2) (Nat.div_pos (Nat.le_of_dvd hn hdv) hd1)
        refine (mul_le_mul_of_nonneg_left he (mass_nonneg K d)).trans ?_
        rw [Nat.cast_div hdv (by positivity : (d : ℝ) ≠ 0), Real.div_rpow (by positivity) (by positivity)]
        exact le_of_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

private lemma initial_range_subpower (A : ℕ → ℝ)
    (hb : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → A n ≤ C * (n : ℝ) ^ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 1 ≤ n → n ≤ X → A n ≤ (X : ℝ) ^ ε := by
  have hδ := half_pos hε
  obtain ⟨C, hC, hbound⟩ := hb (ε / 2) hδ
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop C)] with X hX
  intro n hn hnx
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X from hn.trans hnx)
  calc
    _ ≤ C * (n : ℝ) ^ (ε / 2) := hbound n hn
    _ ≤ (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
      exact mul_le_mul hX (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnx) hδ.le)
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hX0, add_halves]

private lemma prime_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (deg K : ℝ) * Real.log (n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  refine ⟨1 + deg K / δ, by positivity, fun n _ => ?_⟩
  calc
    _ ≤ (deg K : ℝ) * ((n : ℝ) ^ δ / δ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hδ) (by positivity)
    _ = (deg K : ℝ) / δ * (n : ℝ) ^ δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

private lemma low_le {B : ℝ} {f : ℕ → ℂ} {n : ℕ} (U : ℕ) (h : ‖f n‖ ≤ B) :
    ‖low U f n‖ ≤ B := by
  unfold low
  split
  · exact h
  · exact (le_of_eq norm_zero).trans ((norm_nonneg _).trans h)

private lemma conv_le_cube {X n : ℕ} {B : ℝ} {f g : ℕ → ℂ} (hn : 1 ≤ n) (hnx : n ≤ X)
    (ht : (n.divisors.card : ℝ) ≤ B)
    (hf : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖f m‖ ≤ B)
    (hg : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖g m‖ ≤ B) :
    ‖LSeries.convolution f g n‖ ≤ B ^ 3 := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans ht
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => f d * g e)]
  calc
    _ ≤ ∑ d ∈ n.divisors, ‖f d * g (n / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, B * B := by
      refine sum_le_sum fun d hd => ?_
      have hp := Nat.pos_of_mem_divisors hd
      have hle := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
      rw [norm_mul]
      exact mul_le_mul (hf d hp (hle.trans hnx))
        (hg _ (Nat.div_pos hle hp) ((Nat.div_le_self _ _).trans hnx)) (norm_nonneg _) hB
    _ ≤ B * (B * B) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem coeff_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ), (∀ I, ‖ξ I‖ ≤ 1) →
      ∀ U n : ℕ, 1 ≤ n → n ≤ X →
        ‖smallCoeff ξ U n‖ ≤ (X : ℝ) ^ δ ∧
        ‖longCoeff ξ U n‖ ≤ (X : ℝ) ^ δ ∧
        ‖qMuCoeff ξ n‖ ≤ (X : ℝ) ^ δ ∧
        ‖qPrimeCoeff ξ n‖ ≤ (X : ℝ) ^ δ ∧
        ‖qDirCoeff ξ n‖ ≤ (X : ℝ) ^ δ := by
  have hε : 0 < δ / 3 := by positivity
  filter_upwards [
    initial_range_subpower (fun n => (n.divisors.card : ℝ))
      AlpogeAquilaCutoffGap.card_divisors_le_const_rpow _ hε,
    initial_range_subpower (fun n => (qRepCount K n : ℝ)) (repCount_subpower K) _ hε,
    initial_range_subpower (fun n => (deg K : ℝ) * Real.log (n : ℝ)) (prime_growth K) _ hε,
    eventually_ge_atTop 1] with X hτ hr hp hX
  intro ξ hξ U n hn hnx
  let B := (X : ℝ) ^ (δ / 3)
  have hf : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖qMuCoeff ξ m‖ ≤ B :=
    fun m hm hx => (norm_qMuCoeff_le hξ m).trans (hr m hm hx)
  have hg : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖qPrimeCoeff ξ m‖ ≤ B :=
    fun m hm hx => (norm_qPrimeCoeff_le hξ m).trans (hp m hm hx)
  have hd : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖qDirCoeff ξ m‖ ≤ B :=
    fun m hm hx => (norm_qDirCoeff_le hξ m).trans (hr m hm hx)
  have hf' : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖low U (qMuCoeff ξ) m‖ ≤ B :=
    fun m hm hx => low_le U (hf m hm hx)
  have hg' : ∀ m : ℕ, 1 ≤ m → m ≤ X → ‖low U (qPrimeCoeff ξ) m‖ ≤ B :=
    fun m hm hx => low_le U (hg m hm hx)
  have hB : B ≤ (X : ℝ) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by linarith)
  have hB3 : B ^ 3 = (X : ℝ) ^ δ := by
    unfold B
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X), show δ / 3 * ((3 : ℕ) : ℝ) = δ by norm_num]
  exact ⟨(conv_le_cube hn hnx (hτ n hn hnx) hf' hg').trans_eq hB3,
    (conv_le_cube hn hnx (hτ n hn hnx) hf' hd).trans_eq hB3,
    (hf n hn hnx).trans hB, (hg n hn hnx).trans hB, (hd n hn hnx).trans hB⟩

end CubicVaughan
end

end

/- TypeII.TypeII -/
section

open Finset Filter
open Conjectures.Goldbach.TypeIiSpacingBound_aux

namespace CubicTypeII

noncomputable section

private lemma cap_reflect (H : ℕ) (x : ℝ) : cap H (-x) = cap H x := by
  have h : E (-x) = starRingEnd ℂ (E x) := by
    have h0 : E 0 = 1 := by simp [E]
    simpa only [zero_sub, h0, one_mul] using E_sub_conj 0 x
  have hnorm : ‖1 - E (-x)‖ = ‖1 - E x‖ := by
    rw [h, ← Complex.norm_conj (1 - E x), map_sub, map_one]
  have hi : E (-x) = 1 ↔ E x = 1 := by
    rw [h]
    exact ⟨fun h' => (starRingEnd ℂ).injective (h'.trans (map_one _).symm),
      fun h' => by rw [h', map_one]⟩
  unfold cap
  rw [hnorm, if_congr hi rfl rfl]

private lemma cap_period (H q : ℕ) (a x : ℝ) (b : ℤ)
    (hq : 1 ≤ q) (hc : b.natAbs.Coprime q)
    (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ r ∈ range q, cap H (x + r * a)) ≤ 6 * (H + (q : ℝ) * Real.log (2 * q)) := by
  have hcast : (b.natAbs : ℝ) = |(b : ℝ)| := by simp
  by_cases hb : 0 ≤ (b : ℝ)
  · have ha' : |a - (b.natAbs : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      rwa [hcast, abs_of_nonneg hb]
    exact Conjectures.Goldbach.ReciprocalChordSum b.natAbs q a x H hq hc (Nat.cast_nonneg _) ha'
  · have ha' : |-a - (b.natAbs : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [hcast, abs_of_neg (not_le.mp hb), neg_div, ← neg_sub', abs_neg]
      exact ha
    have heq : ∀ r : ℕ, cap H (x + r * a) = cap H (-x + r * -a) := by
      intro r
      rw [show -x + (r : ℝ) * -a = -(x + r * a) by ring, cap_reflect]
    simp_rw [heq]
    exact Conjectures.Goldbach.ReciprocalChordSum b.natAbs q (-a) (-x) H hq hc
      (Nat.cast_nonneg _) ha'

private lemma cap_periods (H q : ℕ) (a x : ℝ) (b : ℤ)
    (hq : 1 ≤ q) (hc : b.natAbs.Coprime q)
    (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (j : ℕ) :
    (∑ r ∈ range (j * q), cap H (x + r * a)) ≤
      (j : ℝ) * (6 * (H + (q : ℝ) * Real.log (2 * q))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, sum_range_add, Nat.cast_succ, add_mul, one_mul]
    refine add_le_add ih ?_
    have heq (r : ℕ) : x + ((j * q + r : ℕ) : ℝ) * a = x + (j * q : ℕ) * a + r * a := by
      push_cast
      ring
    simp_rw [heq]
    exact cap_period H q a _ b hq hc ha

private lemma cap_row (H q V N : ℕ) (a : ℝ) (b : ℤ) (k : ℕ)
    (hq : 1 ≤ q) (hc : b.natAbs.Coprime q)
    (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ l ∈ Ioc V N, cap H (((k : ℝ) - l) * a)) ≤
      ((N : ℝ) / q + 1) * (6 * (H + (q : ℝ) * Real.log (2 * q))) := by
  have heq (l : ℕ) : cap H (((k : ℝ) - l) * a) = cap H (-(k : ℝ) * a + l * a) := by
    rw [show -(k : ℝ) * a + l * a = -(((k : ℝ) - l) * a) by ring, cap_reflect]
  simp_rw [heq]
  have hsub : Ioc V N ⊆ range ((N / q + 1) * q) := by
    intro l hl
    rw [mem_range, Nat.succ_mul]
    exact (mem_Ioc.mp hl).2.trans_lt (Nat.lt_div_mul_add hq)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => cap_nonneg _ _)).trans ?_
  refine (cap_periods H q a _ b hq hc ha _).trans ?_
  have hlog : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

private lemma weighted_rows (H q V N : ℕ) (a : ℝ) (b : ℤ) (g : ℕ → ℂ) (A : ℝ)
    (hq : 1 ≤ q) (hc : b.natAbs.Coprime q)
    (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (hA : 0 ≤ A)
    (hg : ∀ n ∈ Ioc V N, ‖g n‖ ≤ A) :
    (∑ k ∈ Ioc V N, ∑ l ∈ Ioc V N, ‖g k‖ * ‖g l‖ * cap H (((k : ℝ) - l) * a))
      ≤ (N : ℝ) * (A ^ 2 * (((N : ℝ) / q + 1) * (6 * (H + (q : ℝ) * Real.log (2 * q))))) := by
  let R := ((N : ℝ) / q + 1) * (6 * (H + (q : ℝ) * Real.log (2 * q)))
  have hlog : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  calc
    _ ≤ ∑ _k ∈ Ioc V N, A ^ 2 * R := by
      refine sum_le_sum fun k hk => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (cap_row H q V N a b k hq hc ha)
        (sq_nonneg A))
      rw [mul_sum]
      refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (cap_nonneg _ _)
      rw [sq]
      exact mul_le_mul (hg _ hk) (hg _ hl) (norm_nonneg _) hA
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
        (mul_nonneg (sq_nonneg _) hR)

private def row (X V : ℕ) (a : ℝ) (f g : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ Ioc V (X / m), f m * g n *
    Complex.exp (((2 * Real.pi * a * ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma row_as_sum (X V M : ℕ) (a : ℝ) (f g : ℕ → ℂ) {m : ℕ}
    (hM : 1 ≤ M) (hm : M ≤ m) :
    row X V a f g m = f m * ∑ n ∈ Ioc V (X / M),
      (if m * n ≤ X then g n * E ((m : ℝ) * n * a) else 0) := by
  have hpos : 0 < m := hM.trans hm
  have hset : (Ioc V (X / M)).filter (fun n => m * n ≤ X) = Ioc V (X / m) := by
    ext n
    simp only [mem_filter, mem_Ioc]
    have he : n ≤ X / m ↔ m * n ≤ X := by
      rw [Nat.le_div_iff_mul_le hpos, Nat.mul_comm]
    exact ⟨fun h => ⟨h.1.1, he.mpr h.2⟩,
      fun h => ⟨⟨h.1, h.2.trans (Nat.div_le_div_left hm hM)⟩, he.mp h.2⟩⟩
  rw [← sum_filter, hset, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_assoc]
  unfold E
  congr 1
  congr 1
  congr 1
  push_cast
  ring

private lemma box_sq (X V M q : ℕ) (a : ℝ) (b : ℤ) (f g : ℕ → ℂ) (A : ℝ)
    (hM : 1 ≤ M) (hq : 1 ≤ q) (hc : b.natAbs.Coprime q)
    (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (hA : 0 ≤ A)
    (hf : ∀ m ∈ Ico M (M + M), ‖f m‖ ≤ A)
    (hg : ∀ n ∈ Ioc V (X / M), ‖g n‖ ≤ A) :
    ‖∑ m ∈ Ico M (M + M), row X V a f g m‖ ^ 2 ≤
      6 * A ^ 4 * ((M : ℝ) * (X / M : ℕ)) *
        ((((X / M : ℕ) : ℝ) / q + 1) * ((M : ℝ) + q * Real.log (2 * q))) := by
  have hm : (∑ m ∈ Ico M (M + M), ‖f m‖ ^ 2) ≤ (M : ℝ) * A ^ 2 := by
    calc
      _ ≤ ∑ _m ∈ Ico M (M + M), A ^ 2 :=
        sum_le_sum fun m h => (sq_le_sq₀ (norm_nonneg _) hA).mpr (hf m h)
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left]
  rw [sum_congr (s₁ := Ico M (M + M)) (s₂ := Ico M (M + M)) rfl
    (fun m h => row_as_sum X V M a f g hM (mem_Ico.mp h).1)]
  refine (main_aux X M M (Ioc V (X / M)) f g a).trans ?_
  refine (mul_le_mul hm (weighted_rows M q V (X / M) a b g A hq hc ha hA hg)
    (sum_nonneg fun k _ => sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (cap_nonneg _ _))
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

private lemma estimate (x t B A m n q L : ℝ)
    (hx : 0 < x) (ht : 0 < t) (hB : 0 < B) (hprod : B * t = x)
    (hA : 24 ≤ A) (hm : t ≤ m) (hn : t ≤ n) (hmn : m * n ≤ x)
    (htq : t ≤ q) (hqb : q ≤ B) (hL : 0 ≤ L) (hLA : L ≤ A) :
    6 * A ^ 4 * (m * n) * ((n / q + 1) * (m + q * L)) ≤ A ^ 6 * x * B := by
  have hm0 := ht.trans_le hm
  have hn0 := ht.trans_le hn
  have hq := ht.trans_le htq
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hmB : m ≤ B := by
    apply le_of_mul_le_mul_right _ ht
    rw [hprod]
    exact (mul_le_mul_of_nonneg_left hn hm0.le).trans hmn
  have hnB : n ≤ B := by
    apply le_of_mul_le_mul_right _ ht
    rw [hprod, mul_comm n]
    exact (mul_le_mul_of_nonneg_right hm hn0.le).trans hmn
  have hdiv : m * n / q ≤ B := by
    rw [div_le_iff₀ hq]
    exact hmn.trans (hprod.symm.le.trans (mul_le_mul_of_nonneg_left htq hB.le))
  have hrow : (n / q + 1) * (m + q * L) ≤ 4 * A * B := by
    calc
      _ = m * n / q + m + (n + q) * L := by field_simp
      _ ≤ B + B + (B + B) * A :=
        (add_le_add) (add_le_add hdiv hmB)
          (mul_le_mul (add_le_add hnB hqb) hLA hL (by positivity))
      _ ≤ 4 * A * B := by nlinarith only [mul_le_mul_of_nonneg_left hA1 hB.le]
  calc
    _ ≤ 6 * A ^ 4 * x * (4 * A * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmn (by positivity)) hrow
        (by positivity) (by positivity)
    _ = 24 * (A ^ 5 * x * B) := by ring
    _ ≤ A * (A ^ 5 * x * B) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring

private lemma exponent_identity (x δ : ℝ) (hx : 0 < x) :
    (x ^ (δ / 16)) ^ 6 * x * x ^ (1 - δ) = (x ^ (1 - 5 * δ / 16)) ^ 2 := by
  calc
    _ = (x ^ (δ / 16)) ^ 6 * x ^ (1 : ℝ) * x ^ (1 - δ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, ← Real.rpow_add hx,
        ← Real.rpow_mul_natCast hx.le]
      congr 1
      push_cast
      ring

private lemma block (X V M q : ℕ) (a δ : ℝ) (b : ℤ) (f g : ℕ → ℂ)
    (hX : 1 ≤ X) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hA : 24 ≤ (X : ℝ) ^ (δ / 16))
    (hL : Real.log (2 * (X : ℝ)) ≤ (X : ℝ) ^ (δ / 16))
    (hM' : (X : ℝ) ^ δ ≤ M) (hV : (X : ℝ) ^ δ ≤ V)
    (hq : 1 ≤ q) (hc : b.natAbs.Coprime q) (ha : |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hqt : (X : ℝ) ^ δ ≤ q) (hqb : (q : ℝ) ≤ (X : ℝ) ^ (1 - δ))
    (hf : ∀ m ∈ Ico M (M + M), ‖f m‖ ≤ (X : ℝ) ^ (δ / 16))
    (hg : ∀ n ∈ Ioc V X, ‖g n‖ ≤ (X : ℝ) ^ (δ / 16)) :
    ‖∑ m ∈ Ico M (M + M), row X V a f g m‖ ≤ (X : ℝ) ^ (1 - 5 * δ / 16) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  by_cases he : X / M ≤ V
  · have hz : ∀ m ∈ Ico M (M + M), row X V a f g m = 0 := by
      intro m hm
      have hv := (Nat.div_le_div_left (mem_Ico.mp hm).1 hM).trans he
      rw [row, Ioc_eq_empty_of_le hv, sum_empty]
    rw [sum_eq_zero hz, norm_zero]
    exact Real.rpow_nonneg hx0.le _
  have hN : (X : ℝ) ^ δ ≤ ((X / M : ℕ) : ℝ) :=
    hV.trans (Nat.cast_le.mpr (Nat.le_of_not_ge he))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqx : (q : ℝ) ≤ X := hqb.trans
    ((Real.rpow_le_rpow_of_exponent_le hx (show 1 - δ ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _))
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hlogA := (Real.log_le_log (by linarith : (0 : ℝ) < 2 * q)
    (mul_le_mul_of_nonneg_left hqx (by norm_num : (0 : ℝ) ≤ 2))).trans hL
  have hmn : (M : ℝ) * (X / M : ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X M
  have htB : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  apply le_of_sq_le_sq _ (by positivity)
  refine (box_sq X V M q a b f g _ hM hq hc ha (by positivity) hf ?_).trans ?_
  · intro n hn
    exact hg n (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,
      (mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _)⟩)
  · exact (estimate _ _ _ _ _ _ _ _ hx0 (by positivity) (by positivity) htB hA hM' hN
      hmn hqt hqb hlog hlogA).trans_eq (exponent_identity _ _ hx0)

private lemma growth (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ 24 ≤ (X : ℝ) ^ (δ / 16) ∧
      Real.log (2 * (X : ℝ)) ≤ (X : ℝ) ^ (δ / 16) ∧
      ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (δ / 16) := by
  have he : 0 < δ / 16 := by positivity
  have h1 := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h2 := (isLittleO_log_rpow_atTop he).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  filter_upwards [eventually_ge_atTop 1, h1.eventually (eventually_ge_atTop 24),
    tendsto_natCast_atTop_atTop.eventually h2] with X hX hA hl
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  change (24 : ℝ) ≤ (X : ℝ) ^ (δ / 16) at hA
  change ‖Real.log (X : ℝ)‖ ≤ 1 / 4 * ‖(X : ℝ) ^ (δ / 16)‖ at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx _)] at hl
  have hlog := (le_abs_self _).trans hl
  refine ⟨hX, hA, ?_, ?_⟩
  · rw [Real.log_mul (by norm_num) hx.ne']
    linarith only [hA, hlog, Real.log_two_lt_d9]
  · have hp : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlp := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hlp
    rw [Nat.cast_add, Nat.cast_one]
    have hhalf : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have ht := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 X))
    linarith only [hlog, hlp, ht, hA]

private lemma cover (X U V : ℕ) (a : ℝ) (f g : ℕ → ℂ) :
    (∑ m ∈ Ioc U X, row X V a f g m) =
      ∑ i ∈ range (Nat.log 2 X + 1),
        ∑ m ∈ Ico ((U + 1) * 2 ^ i) ((U + 1) * 2 ^ i + (U + 1) * 2 ^ i),
          row X V a f g m := by
  let k := Nat.log 2 X + 1
  let D : ℕ → ℕ := fun i => (U + 1) * 2 ^ i
  let S : ℕ → ℂ := fun i => ∑ m ∈ range (D i), row X V a f g m
  have hD : ∀ i : ℕ, U + 1 ≤ D i := fun i =>
    Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ) ^ i)
  have htop : X < D k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos U))
  have hz : D 0 = U + 1 := by simp [D]
  have hstep (i : ℕ) : D (i + 1) = D i + D i := by
    dsimp [D]
    rw [pow_succ, ← mul_assoc, mul_two]
  have hblock (i : ℕ) :
      (∑ m ∈ Ico (D i) (D i + D i), row X V a f g m) = S (i + 1) - S i := by
    rw [sum_Ico_eq_sub _ (Nat.le_add_right _ _)]
    dsimp [S]
    rw [hstep]
  calc
    _ = ∑ m ∈ Ico (D 0) (D k), row X V a f g m := by
      apply sum_subset
      · intro m hm
        rw [mem_Ico, hz]
        exact ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans_lt htop⟩
      · intro m hm hm'
        have hlow := (hD 0).trans (mem_Ico.mp hm).1
        have hgt : X < m := lt_of_not_ge fun h => hm' (mem_Ioc.mpr ⟨hlow, h⟩)
        rw [row, Nat.div_eq_of_lt hgt, Ioc_eq_empty_of_le (Nat.zero_le V), sum_empty]
    _ = S k - S 0 := sum_Ico_eq_sub _ (hz.le.trans (hD k))
    _ = _ := by
      rw [← sum_range_sub S k]
      exact sum_congr rfl (fun i _ => (hblock i).symm)

/-- A hyperbolic Type II estimate for coefficients with a small power loss.
The rational approximation may have signed numerator. -/
theorem hyperbola (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (U V : ℕ) (a : ℝ) (b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
      (X : ℝ) ^ δ ≤ U → (X : ℝ) ^ δ ≤ V →
      1 ≤ q → b.natAbs.Coprime q → |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (X : ℝ) ^ δ ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
      (∀ m ∈ Ioc U X, ‖f m‖ ≤ (X : ℝ) ^ (δ / 16)) →
      (∀ n ∈ Ioc V X, ‖g n‖ ≤ (X : ℝ) ^ (δ / 16)) →
      ‖∑ m ∈ Ioc U X, ∑ n ∈ Ioc V (X / m), f m * g n *
        Complex.exp (((2 * Real.pi * a * ((m * n : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (X : ℝ) ^ (1 - δ / 4) := by
  filter_upwards [growth δ hδ] with X h
  obtain ⟨hX, hA, hL, hK⟩ := h
  intro U V a b q f g hU hV hq hc ha htq hqb hf hg
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  let F : ℕ → ℂ := fun m => if m ≤ X then f m else 0
  have he (m : ℕ) (hm : m ∈ Ioc U X) : row X V a f g m = row X V a F g m := by
    simp only [row, F, ite_eq_left (mem_Ioc.mp hm).2]
  change ‖∑ m ∈ Ioc U X, row X V a f g m‖ ≤ _
  rw [sum_congr rfl he, cover]
  calc
    _ ≤ ∑ _i ∈ range (Nat.log 2 X + 1), (X : ℝ) ^ (1 - 5 * δ / 16) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      let M := (U + 1) * 2 ^ i
      have hM : U + 1 ≤ M := Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ) ^ i)
      have hM1 : 1 ≤ M := by omega
      have hM' : (X : ℝ) ^ δ ≤ M := hU.trans (Nat.cast_le.mpr (by omega))
      refine block X V M q a δ b F g hX hδ hM1 hA hL hM' hV hq hc ha htq hqb ?_ hg
      intro m hm
      have hum := hM.trans (mem_Ico.mp hm).1
      dsimp only [F]
      split_ifs with hmx
      · exact hf _ (mem_Ioc.mpr ⟨hum, hmx⟩)
      · rw [norm_zero]
        positivity
    _ ≤ (X : ℝ) ^ (δ / 16) * (X : ℝ) ^ (1 - 5 * δ / 16) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hx]
      congr 1
      ring

end
end CubicTypeII

end

/- Vaughan.Minor -/
section

open Finset NumberField CMGold Filter

noncomputable section
namespace CubicVaughan

variable {K : Type} [Field K] [NumberField K]

private def osc (a : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma osc_mul (a : ℝ) (m n : ℕ) :
    osc a (m * n) = osc (a * m) n := by
  simp only [osc, Nat.cast_mul, mul_assoc]

private lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)

private lemma log_nat_mono {n m : ℕ} (h : n ≤ m) :
    Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using log_nat_nonneg m
  · exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

private lemma log_shift_bound (f : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (hf : ∀ n : ℕ, n ≤ N → ‖∑ k ∈ Icc 1 n, f k‖ ≤ B) :
    ‖(∑ k ∈ Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k) -
      (Real.log (N : ℝ) : ℂ) * ∑ k ∈ Icc 1 N, f k‖ ≤ Real.log (N : ℝ) * B := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk => hf k (hk.trans (Nat.le_succ n)))
    have h := log_nat_mono (Nat.le_succ n)
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have he (a b c d e : ℂ) : a + b * e - b * (c + e) = a - d * c - (b - d) * c := by ring
    rw [he _ _ _ (Real.log (n : ℝ) : ℂ)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h)]
    have hb := mul_le_mul_of_nonneg_left (hf n (Nat.le_succ n)) (sub_nonneg.mpr h)
    exact (add_le_add ih' hb).trans_eq (by ring)

private lemma log_sum_bound (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) {N X : ℕ} (hN : N ≤ X)
    (hf : ∀ n : ℕ, n ≤ N → ‖∑ k ∈ Icc 1 n, f k‖ ≤ B) :
    ‖∑ k ∈ Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k‖ ≤ 2 * Real.log (X : ℝ) * B := by
  let w := (Real.log (N : ℝ) : ℂ) * ∑ k ∈ Icc 1 N, f k
  have hw : ‖w‖ ≤ Real.log (N : ℝ) * B := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_nat_nonneg N)]
    exact mul_le_mul_of_nonneg_left (hf N le_rfl) (log_nat_nonneg N)
  conv_lhs =>
    arg 1
    rw [← sub_add_cancel (∑ k ∈ Icc 1 N, (Real.log (k : ℝ) : ℂ) * f k) w]
  refine (norm_add_le _ _).trans ((add_le_add (log_shift_bound f B N hf) hw).trans ?_)
  rw [← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_nat_mono hN) (by norm_num)) hB

private lemma bound_initial {X N : ℕ} {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hN : (N : ℝ) ≤ H ^ 4) (hNX : N ≤ X) (f g : ℕ → ℂ)
    (hf : ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖f n‖ ≤ H)
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ X → ‖g n‖ ≤ H ^ 3 * D) :
    ‖∑ n ∈ Icc 1 N, f n * g n‖ ≤ H ^ 8 * D := by
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, H * (H ^ 3 * D) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨hn, hnx⟩ := mem_Icc.mp hn
      rw [norm_mul]
      exact mul_le_mul (hf n hn (hnx.trans hNX)) (hg n hn (hnx.trans hNX)) (norm_nonneg _) hH
    _ = (N : ℝ) * (H * (H ^ 3 * D)) := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    _ ≤ H ^ 4 * (H * (H ^ 3 * D)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

private lemma sharp_from_saving (ξ : Ideal (𝓞 K) →*₀ ℂ) {C H : ℝ}
    (hS : ∀ X : ℕ, 1 ≤ X → ∀ a : ℝ, ‖∑ n ∈ Icc 1 X, qDirCoeff ξ n * osc a n‖ ≤
      C * (X : ℝ) ^ (15 / 16 : ℝ))
    (hH : 0 ≤ H) (hC : C ≤ H) (X N m : ℕ) (hNX : N ≤ X) (a : ℝ) :
    ‖∑ n ∈ Icc 1 N, qDirCoeff ξ n * osc a (m * n)‖ ≤ H * (X : ℝ) ^ (15 / 16 : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1), sum_empty, norm_zero]
    positivity
  · simp_rw [osc_mul]
    refine (hS N (Nat.pos_of_ne_zero hN) _).trans ?_
    exact mul_le_mul hC (Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNX)
      (by norm_num)) (by positivity) hH

private lemma initial_bounds (ξ : Ideal (𝓞 K) →*₀ ℂ) {C H : ℝ}
    (hS : ∀ X : ℕ, 1 ≤ X → ∀ a : ℝ, ‖∑ n ∈ Icc 1 X, qDirCoeff ξ n * osc a n‖ ≤
      C * (X : ℝ) ^ (15 / 16 : ℝ))
    {X U : ℕ} (a : ℝ) (hX : 1 ≤ X) (hH : 2 ≤ H) (hC : C ≤ H)
    (hlog : Real.log (X : ℝ) ≤ H) (hU : 1 ≤ U) (hUX : U ^ 2 ≤ X)
    (hUH : (U : ℝ) ^ 2 ≤ H ^ 4)
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ X →
      ‖smallCoeff ξ U n‖ ≤ H ∧ ‖qMuCoeff ξ n‖ ≤ H ∧ ‖qPrimeCoeff ξ n‖ ≤ H) :
    ‖∑ n ∈ Icc 1 U, qPrimeCoeff ξ n * osc a n‖ ≤ H ^ 8 * (X : ℝ) ^ (15 / 16 : ℝ) ∧
    ‖∑ m ∈ Icc 1 U, qMuCoeff ξ m * ∑ n ∈ Icc 1 (X / m),
      (Real.log (n : ℝ) : ℂ) * qDirCoeff ξ n * osc a (m * n)‖ ≤
      H ^ 8 * (X : ℝ) ^ (15 / 16 : ℝ) ∧
    ‖∑ m ∈ Icc 1 (U ^ 2), smallCoeff ξ U m * ∑ n ∈ Icc 1 (X / m),
      qDirCoeff ξ n * osc a (m * n)‖ ≤ H ^ 8 * (X : ℝ) ^ (15 / 16 : ℝ) := by
  have hU' : U ≤ U ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hU
  have hU4 : (U : ℝ) ≤ H ^ 4 := (Nat.cast_le.mpr hU').trans (by rw [Nat.cast_pow]; exact hUH)
  have hh : 0 ≤ H := by linarith only [hH]
  have hh1 : 1 ≤ H := by linarith only [hH]
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hsup := sharp_from_saving ξ hS hh hC X
  refine ⟨bound_initial hh (by positivity) hU4 (hU'.trans hUX) _ _
      (fun n hn hn' => (hc n hn hn').2.2) ?_,
    bound_initial hh (by positivity) hU4 (hU'.trans hUX) _ _
      (fun n hn hn' => (hc n hn hn').2.1) ?_,
    bound_initial hh (by positivity) (by rw [Nat.cast_pow]; exact hUH) hUX _ _
      (fun n hn hn' => (hc n hn hn').1) ?_⟩
  · intro n _ _
    rw [osc, Complex.norm_exp_ofReal_mul_I]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh1)
      (Real.one_le_rpow hx (by norm_num))
  · intro m _ _
    simp only [mul_assoc]
    refine (log_sum_bound (fun n => qDirCoeff ξ n * osc a (m * n))
      (B := H * (X : ℝ) ^ (15 / 16 : ℝ)) (by positivity) (Nat.div_le_self X m)
      (fun n hn => hsup n m (hn.trans (Nat.div_le_self X m)) a)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show H ^ 3 = H * H * H by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hH hlog (log_nat_nonneg X) hh) hh
  · intro m _ _
    refine (hsup _ m (Nat.div_le_self X m) a).trans ?_
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hh1 (by decide : (3 : ℕ) ≠ 0)) (by positivity)

private lemma growth_minor (ε C : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ X ∧ 4 ≤ (X : ℝ) ^ (ε / 8) ∧
      C ≤ (X : ℝ) ^ ε ∧ Real.log (X : ℝ) ≤ (X : ℝ) ^ ε := by
  have h₁ := (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have h₂ := (tendsto_rpow_atTop (show 0 < ε / 8 by positivity)).comp
    tendsto_natCast_atTop_atTop
  have h₃ := (isLittleO_log_rpow_atTop hε).bound zero_lt_one
  filter_upwards [eventually_ge_atTop 1, h₂.eventually (eventually_ge_atTop 4),
    h₁.eventually (eventually_ge_atTop C), tendsto_natCast_atTop_atTop.eventually h₃]
    with X hX h4 hC hl
  refine ⟨hX, h4, hC, ?_⟩
  change ‖Real.log (X : ℝ)‖ ≤ 1 * ‖(X : ℝ) ^ ε‖ at hl
  rwa [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nat_nonneg X),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) ε)] at hl

private lemma four_terms {z w u v : ℂ} {B : ℝ}
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖z + w - u - v‖ ≤ 4 * B := by
  have h := (norm_add_le z w).trans (add_le_add hz hw)
  have h' := (norm_sub_le (z + w) u).trans (add_le_add h hu)
  exact ((norm_sub_le (z + w - u) v).trans (add_le_add h' hv)).trans_eq (by ring)

theorem trace_minor_arc (ξ : Ideal (𝓞 K) →*₀ ℂ) (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hS : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 1 ≤ Y → ∀ a : ℝ,
      ‖∑ n ∈ Icc 1 Y, qDirCoeff ξ n *
        Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      C * (Y : ℝ) ^ (15 / 16 : ℝ)) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, ∀ b : ℤ, ∀ q : ℕ,
        1 ≤ q → b.natAbs.Coprime q → |a - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        (X : ℝ) ^ δ ≤ q → (q : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
        ‖∑ n ∈ Icc 1 X, qPrimeCoeff ξ n *
          Complex.exp (((2 * Real.pi * a * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (X : ℝ) ^ (1 - ρ) := by
  obtain ⟨C, _, hS⟩ := hS
  intro δ hδ _
  let ε := min δ (1 / 256)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεu : ε ≤ 1 / 256 := min_le_right _ _
  refine ⟨ε / 8, by positivity, ?_⟩
  filter_upwards [growth_minor ε C hε, coeff_bound K (ε / 16) (by positivity),
    CubicTypeII.hyperbola ε hε] with X h hc hII
  obtain ⟨hX, h4, hC, hlog⟩ := h
  intro a b q hq hb ha hqa hqb
  let H := (X : ℝ) ^ ε
  let U := ⌈H⌉₊
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hxp : 0 < (X : ℝ) := by positivity
  have hH : 2 ≤ H := by
    exact (show (2 : ℝ) ≤ 4 by norm_num).trans
      (h4.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hε])))
  have hHu : H ≤ (U : ℝ) := Nat.le_ceil H
  have hU : 1 ≤ U := by
    have hU' : (1 : ℝ) ≤ U := by linarith only [hH, hHu]
    exact_mod_cast hU'
  have hUH : (U : ℝ) ^ 2 ≤ H ^ 4 := by
    have h' : (U : ℝ) ≤ H ^ 2 :=
      (Nat.ceil_lt_add_one (show 0 ≤ H by linarith only [hH])).le.trans (by nlinarith only [hH])
    rw [show H ^ 4 = (H ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (Nat.cast_nonneg U) h' 2
  have hUX : U ^ 2 ≤ X := by
    have h' : ((U ^ 2 : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow]
      refine hUH.trans ?_
      rw [show H ^ 4 = (X : ℝ) ^ (ε * ((4 : ℕ) : ℝ)) from
        (Real.rpow_mul_natCast hxp.le ε 4).symm]
      simpa using Real.rpow_le_rpow_of_exponent_le hx
        (show ε * ((4 : ℕ) : ℝ) ≤ 1 by norm_num; linarith only [hεu])
    exact_mod_cast h'
  have hUX' : U ≤ X := (show U ≤ U ^ 2 by rw [sq]; exact Nat.le_mul_of_pos_right _ hU).trans hUX
  have hf := hc ξ hξ U
  have hweak : (X : ℝ) ^ (ε / 16) ≤ H :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hε])
  have hcc : ∀ n : ℕ, 1 ≤ n → n ≤ X →
      ‖smallCoeff ξ U n‖ ≤ H ∧ ‖qMuCoeff ξ n‖ ≤ H ∧ ‖qPrimeCoeff ξ n‖ ≤ H := by
    intro n hn hn'
    obtain ⟨h₁, _, h₂, h₃, _⟩ := hf n hn hn'
    exact ⟨h₁.trans hweak, h₂.trans hweak, h₃.trans hweak⟩
  have hscale : H ^ 8 * (X : ℝ) ^ (15 / 16 : ℝ) ≤ (X : ℝ) ^ (1 - ε / 4) := by
    unfold H
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith only [hεu]
  obtain ⟨hA, hB, hD⟩ := initial_bounds ξ hS a hX hH hC hlog hU hUX hUH hcc
  have hE := hII U U a b q (qPrimeCoeff ξ) (longCoeff ξ U) hHu hHu hq hb ha
    ((Real.rpow_le_rpow_of_exponent_le hx hεδ).trans hqa)
    (hqb.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hεδ])))
    (fun m hm => (hf m (hU.trans (mem_Ioc.mp hm).1.le) (mem_Ioc.mp hm).2).2.2.2.1)
    (fun n hn => (hf n (hU.trans (mem_Ioc.mp hn).1.le) (mem_Ioc.mp hn).2).2.1)
  rw [vaughan ξ X U a hU hUX']
  refine (four_terms (hA.trans hscale) (hB.trans hscale) (hD.trans hscale) hE).trans ?_
  refine (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (X : ℝ) ^ (1 - ε / 4))).trans_eq ?_
  rw [← Real.rpow_add hxp]
  congr 1
  ring

end CubicVaughan
end

end
